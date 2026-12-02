/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G036.Coordinates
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
def q11EdgeS004G036082E2U : Rat := ((-924570632366258 : Rat) / 3264803286055625)
def q11EdgeS004G036082E2LogArgument : Rat := ((11865111000211315056766756922564 : Rat) / 10658940496639607161570594140625)
def q11EdgeS004G036082E2AtanArgument : Rat := ((-462285316183129 : Rat) / 1659087109375000)
theorem q11EdgeS004G036082E2U_exact : q11EdgeS004G036082X - 2 = q11EdgeS004G036082E2U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 1 - (2 : Int) * 3264803286055625) * (3264803286055625 : Int) = (-924570632366258 : Int) * 3264803286055625 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082X - (2 : Rat)) = N3.frac (-924570632366258) (3264803286055625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082E2U = N3.frac (-924570632366258) (3264803286055625) := rfl
  have hInt9 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-924570632366258 : Int) * 3264803286055625 = (-924570632366258 : Int) * 3264803286055625 := rfl
  have hBridge12 : (q11EdgeS004G036082X - (2 : Rat)) = q11EdgeS004G036082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082E2LogArgument_exact : q11EdgeS004G036082E2U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082E2LogArgument := by
  have hBridge1 : q11EdgeS004G036082E2U = N3.frac (-924570632366258) (3264803286055625) := rfl
  have hInt2 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-924570632366258 : Int) * (-924570632366258 : Int) * (10658940496639607161570594140625 : Int) = (854830854234142205204256922564 : Int) * 3264803286055625 * 3264803286055625 := rfl
  have hBridge6 : (q11EdgeS004G036082E2U * q11EdgeS004G036082E2U) = N3.frac (854830854234142205204256922564) (10658940496639607161570594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2U ^ 2) = (q11EdgeS004G036082E2U * q11EdgeS004G036082E2U) := pow_two q11EdgeS004G036082E2U
  have hBridge8 : (q11EdgeS004G036082E2U ^ 2) = N3.frac (854830854234142205204256922564) (10658940496639607161570594140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt10 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5309078750000 : Int) * (5309078750000 : Int) * (27286887671397394333620721 : Int) = (28186317173701562500000000 : Int) * 5223685257689 * 5223685257689 := rfl
  have hBridge14 : (q11EdgeS004G036082Y * q11EdgeS004G036082Y) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G036082Y ^ 2) = (q11EdgeS004G036082Y * q11EdgeS004G036082Y) := pow_two q11EdgeS004G036082Y
  have hBridge16 : (q11EdgeS004G036082Y ^ 2) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := hBridge15.trans hBridge14
  have hInt17 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((854830854234142205204256922564 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 10658940496639607161570594140625) * (10658940496639607161570594140625 : Int) = (11865111000211315056766756922564 : Int) * 10658940496639607161570594140625 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082E2U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (11865111000211315056766756922564) (10658940496639607161570594140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082E2LogArgument = N3.frac (11865111000211315056766756922564) (10658940496639607161570594140625) := rfl
  have hInt23 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11865111000211315056766756922564 : Int) * 10658940496639607161570594140625 = (11865111000211315056766756922564 : Int) * 10658940496639607161570594140625 := rfl
  have hBridge26 : ((q11EdgeS004G036082E2U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082E2AtanArgument_exact : q11EdgeS004G036082E2U / q11EdgeS004G036082Y = q11EdgeS004G036082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G036082E2U = N3.frac (-924570632366258) (3264803286055625) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1659087109375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-924570632366258 : Int) * 5223685257689 * (1659087109375000 : Int) = (-462285316183129 : Int) * 3264803286055625 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082E2U / q11EdgeS004G036082Y) = N3.frac (-462285316183129) (1659087109375000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082E2AtanArgument = N3.frac (-462285316183129) (1659087109375000) := rfl
  have hInt10 : (1659087109375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1659087109375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-462285316183129 : Int) * 1659087109375000 = (-462285316183129 : Int) * 1659087109375000 := rfl
  have hBridge13 : (q11EdgeS004G036082E2U / q11EdgeS004G036082Y) = q11EdgeS004G036082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082E2LogK : Int := 0
def q11EdgeS004G036082E2LogDown : Rat := ((1223932858401 : Rat) / 1099511627776)
def q11EdgeS004G036082E2LogUp : Rat := ((611966429201 : Rat) / 549755813888)
def q11EdgeS004G036082E2LogY : Rat := ((124421230625 : Rat) / 2323444486177)
theorem q11EdgeS004G036082E2LogK_exact : logRed q11EdgeS004G036082E2LogArgument = q11EdgeS004G036082E2LogK := by
  have hBridge1 : q11EdgeS004G036082E2LogArgument = N3.frac (11865111000211315056766756922564) (10658940496639607161570594140625) := rfl
  have hInt2 : (10658940496639607161570594140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2627396645066375266836755107334 : Int) * 11865111000211315056766756922564 + (-2924714031861191219426925793767 : Int) * 10658940496639607161570594140625 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082E2LogArgument.num = (11865111000211315056766756922564 : Int) ∧ q11EdgeS004G036082E2LogArgument.den = (10658940496639607161570594140625 : Nat) := N3.canonical hInt2 (2627396645066375266836755107334) (-2924714031861191219426925793767) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 103 ≤ 11865111000211315056766756922564 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (11865111000211315056766756922564 : Nat) < 2 ^ (103 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 11865111000211315056766756922564 = 103 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 103 ≤ 10658940496639607161570594140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10658940496639607161570594140625 : Nat) < 2 ^ (103 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10658940496639607161570594140625 = 103 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11865111000211315056766756922564 : Int) * 1 * (10658940496639607161570594140625 : Int) = (11865111000211315056766756922564 : Int) * 10658940496639607161570594140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082E2LogArgument / pow2z (0 : Int)) = N3.frac (11865111000211315056766756922564) (10658940496639607161570594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10658940496639607161570594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10658940496639607161570594140624 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (11865111000211315056766756922564 : Int) * 3 ≤ (4 : Int) * 10658940496639607161570594140625 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7040428985924483475982105794808 rfl
  have hBridge42 : (q11EdgeS004G036082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10658940496639607161570594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10658940496639607161570594140624 rfl
  have hInt45 : (2 : Int) * 10658940496639607161570594140625 ≤ (11865111000211315056766756922564 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14277452007354730847159082486442 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G036082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (103 : Int) - 103 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G036082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11865111000211315056766756922564 : Int) - (Nat.log2 10658940496639607161570594140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G036082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G036082E2LogDown_exact : rdn (q11EdgeS004G036082E2LogArgument / pow2z q11EdgeS004G036082E2LogK) = q11EdgeS004G036082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G036082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G036082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E2LogArgument = N3.frac (11865111000211315056766756922564) (10658940496639607161570594140625) := rfl
  have hInt10 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11865111000211315056766756922564 : Int) * 1 * (10658940496639607161570594140625 : Int) = (11865111000211315056766756922564 : Int) * 10658940496639607161570594140625 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E2LogArgument / pow2z q11EdgeS004G036082E2LogK) = N3.frac (11865111000211315056766756922564) (10658940496639607161570594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10658940496639607161570594140625 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1223932858401 : Int) * 10658940496639607161570594140625 ≤ (11865111000211315056766756922564 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6977569628347220409841616897039 rfl
  have hInt18 : (11865111000211315056766756922564 : Int) * 1099511627776 < ((1223932858401 : Int)+1) * 10658940496639607161570594140625 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3681370868292386751728977243585 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082E2LogArgument / pow2z q11EdgeS004G036082E2LogK)) = N3.frac (1223932858401) 1099511627776 := root129_rdn_cert (1223932858401 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082E2LogDown = N3.frac (1223932858401) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1223932858401 : Int) * 1099511627776 = (1223932858401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082E2LogArgument / pow2z q11EdgeS004G036082E2LogK)) = q11EdgeS004G036082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082E2LogUp_exact : rup (q11EdgeS004G036082E2LogArgument / pow2z q11EdgeS004G036082E2LogK) = q11EdgeS004G036082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G036082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G036082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E2LogArgument = N3.frac (11865111000211315056766756922564) (10658940496639607161570594140625) := rfl
  have hInt10 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11865111000211315056766756922564 : Int) * 1 * (10658940496639607161570594140625 : Int) = (11865111000211315056766756922564 : Int) * 10658940496639607161570594140625 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E2LogArgument / pow2z q11EdgeS004G036082E2LogK) = N3.frac (11865111000211315056766756922564) (10658940496639607161570594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10658940496639607161570594140625 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1223932858402 : Int)-1) * 10658940496639607161570594140625 < (11865111000211315056766756922564 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6977569628347220409841616897038 rfl
  have hInt18 : (11865111000211315056766756922564 : Int) * 1099511627776 ≤ (1223932858402 : Int) * 10658940496639607161570594140625 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3681370868292386751728977243586 rfl
  have hBridge19 : (rup (q11EdgeS004G036082E2LogArgument / pow2z q11EdgeS004G036082E2LogK)) = N3.frac (1223932858402) 1099511627776 := root129_rup_cert (1223932858402 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082E2LogUp = N3.frac (611966429201) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1223932858402 : Int) * 549755813888 = (611966429201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082E2LogArgument / pow2z q11EdgeS004G036082E2LogK)) = q11EdgeS004G036082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082E2LogY_exact : logCoordinate q11EdgeS004G036082E2LogDown = q11EdgeS004G036082E2LogY := by
  have hBridge1 : q11EdgeS004G036082E2LogDown = N3.frac (1223932858401) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1223932858401 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (124421230625 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082E2LogDown - (1 : Rat)) = N3.frac (124421230625) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1223932858401 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2323444486177 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082E2LogDown + (1 : Rat)) = N3.frac (2323444486177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124421230625 : Int) * 1099511627776 * (2323444486177 : Int) = (124421230625 : Int) * 1099511627776 * (2323444486177 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082E2LogDown - (1 : Rat)) / (q11EdgeS004G036082E2LogDown + (1 : Rat))) = N3.frac (124421230625) (2323444486177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082E2LogDown = ((q11EdgeS004G036082E2LogDown - (1 : Rat)) / (q11EdgeS004G036082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082E2LogDown = N3.frac (124421230625) (2323444486177) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt23 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124421230625 : Int) * 2323444486177 = (124421230625 : Int) * 2323444486177 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082E2LogDown = q11EdgeS004G036082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082E2LogH0 : Rat := ((3180327821161683853774628871887734913876032992841448322967090998101282889865421868770283350953153328083016922300260336512235132 : Rat) / 3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757)
def q11EdgeS004G036082E2LogH1 : Rat := ((196525319927021525925057100264629589355681521664554635470106168594830146655015745851742749964011552711 : Rat) / 588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133)
def q11EdgeS004G036082E2LogH2 : Rat := ((109249053449322098231049220586807844579777144843964123784846956693948776845152 : Rat) / 545126181864234101919628212543828002628658007990242851830884046690583737741385)
def q11EdgeS004G036082E2LogH3 : Rat := ((2891573454942756286343965461278990407510114624053359 : Rat) / 20195863938610449388354366590562233721388975135561013)
def q11EdgeS004G036082E2LogH4 : Rat := ((59521662867481493925844244 : Rat) / 534441033754284050863457571)
def q11EdgeS004G036082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082E2LogP1 : Rat := ((15480642630239437890625 : Rat) / 5398394280346303544075329)
def q11EdgeS004G036082E2LogP2 : Rat := ((239650296245186621733750635190966949462890625 : Rat) / 29142660806075684543079894070075373335337626458241)
def q11EdgeS004G036082E2LogP3 : Rat := ((3709940592402746310137788435444260181236159232835829257965087890625 : Rat) / 157323573409591371405376107516256277814908516014500101538494674369576836289)
def q11EdgeS004G036082E2LogP4 : Rat := ((57432264490405709007583225304615811266541305359865300373942435845755971968173980712890625 : Rat) / 849294678857979867570474623035296012272493194998609209487950234081183035351137716432774361716814081)
def q11EdgeS004G036082E2LogP5 : Rat := ((889088362021361305121567704438763553260924957335462019821408367575518804781681326867328607477247714996337890625 : Rat) / 4584827536675469206700444521562897027922040394237074264907448356791285378172080711920828831325402766949891780533168951907649)
def q11EdgeS004G036082E2LogP6 : Rat := ((13763659199157640232679009449855268467445291402434210266814020508264126112418950659784278535676882032845469439052976667881011962890625 : Rat) / 24750706750363085206692692816315938879827496595219647690063369313683602904626809142976832704530689855452118145106339479298522465379887493386307291521)
theorem q11EdgeS004G036082E2LogH6_exact : hsum (q11EdgeS004G036082E2LogY ^ 2) 6 0 = q11EdgeS004G036082E2LogH6 := by
  have hBridge1 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt2 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge6 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge8 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082E2LogH5_exact : hsum (q11EdgeS004G036082E2LogY ^ 2) 5 1 = q11EdgeS004G036082E2LogH5 := by
  have hBridge1 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt2 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge6 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge8 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15480642630239437890625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5398394280346303544075329 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH6)) = q11EdgeS004G036082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082E2LogY ^ 2) 5 0 q11EdgeS004G036082E2LogH6 q11EdgeS004G036082E2LogH5 q11EdgeS004G036082E2LogH6_exact hBridge32
theorem q11EdgeS004G036082E2LogH4_exact : hsum (q11EdgeS004G036082E2LogY ^ 2) 4 2 = q11EdgeS004G036082E2LogH4 := by
  have hBridge1 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt2 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge6 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge8 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E2LogH4 = N3.frac (59521662867481493925844244) (534441033754284050863457571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59382337083809338984828619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15480642630239437890625 : Int) * (1 : Int) * (59382337083809338984828619 : Int) = (15480642630239437890625 : Int) * 5398394280346303544075329 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH5) = N3.frac (15480642630239437890625) (59382337083809338984828619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59382337083809338984828619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (534441033754284050863457571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59382337083809338984828619 + (15480642630239437890625 : Int) * 9) * (534441033754284050863457571 : Int) = (59521662867481493925844244 : Int) * 9 * 59382337083809338984828619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH5)) = N3.frac (59521662867481493925844244) (534441033754284050863457571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (534441033754284050863457571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (534441033754284050863457571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59521662867481493925844244 : Int) * 534441033754284050863457571 = (59521662867481493925844244 : Int) * 534441033754284050863457571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH5)) = q11EdgeS004G036082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082E2LogY ^ 2) 4 1 q11EdgeS004G036082E2LogH5 q11EdgeS004G036082E2LogH4 q11EdgeS004G036082E2LogH5_exact hBridge32
theorem q11EdgeS004G036082E2LogH3_exact : hsum (q11EdgeS004G036082E2LogY ^ 2) 3 3 = q11EdgeS004G036082E2LogH3 := by
  have hBridge1 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt2 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge6 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge8 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E2LogH3 = N3.frac (2891573454942756286343965461278990407510114624053359) (20195863938610449388354366590562233721388975135561013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082E2LogH4 = N3.frac (59521662867481493925844244) (534441033754284050863457571) := rfl
  have hInt19 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (534441033754284050863457571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2885123419801492769764909512937461960198425019365859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15480642630239437890625 : Int) * (59521662867481493925844244 : Int) * (2885123419801492769764909512937461960198425019365859 : Int) = (921433591609073797007992620218349615955657812500 : Int) * 5398394280346303544075329 * 534441033754284050863457571 := rfl
  have hBridge23 : ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH4) = N3.frac (921433591609073797007992620218349615955657812500) (2885123419801492769764909512937461960198425019365859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2885123419801492769764909512937461960198425019365859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20195863938610449388354366590562233721388975135561013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2885123419801492769764909512937461960198425019365859 + (921433591609073797007992620218349615955657812500 : Int) * 7) * (20195863938610449388354366590562233721388975135561013 : Int) = (2891573454942756286343965461278990407510114624053359 : Int) * 7 * 2885123419801492769764909512937461960198425019365859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH4)) = N3.frac (2891573454942756286343965461278990407510114624053359) (20195863938610449388354366590562233721388975135561013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20195863938610449388354366590562233721388975135561013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20195863938610449388354366590562233721388975135561013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2891573454942756286343965461278990407510114624053359 : Int) * 20195863938610449388354366590562233721388975135561013 = (2891573454942756286343965461278990407510114624053359 : Int) * 20195863938610449388354366590562233721388975135561013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH4)) = q11EdgeS004G036082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082E2LogY ^ 2) 3 2 q11EdgeS004G036082E2LogH4 q11EdgeS004G036082E2LogH3 q11EdgeS004G036082E2LogH4_exact hBridge32
theorem q11EdgeS004G036082E2LogH2_exact : hsum (q11EdgeS004G036082E2LogY ^ 2) 2 4 = q11EdgeS004G036082E2LogH2 := by
  have hBridge1 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt2 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge6 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge8 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E2LogH2 = N3.frac (109249053449322098231049220586807844579777144843964123784846956693948776845152) (545126181864234101919628212543828002628658007990242851830884046690583737741385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082E2LogH3 = N3.frac (2891573454942756286343965461278990407510114624053359) (20195863938610449388354366590562233721388975135561013) := rfl
  have hInt19 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20195863938610449388354366590562233721388975135561013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109025236372846820383925642508765600525731601598048570366176809338116747548277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15480642630239437890625 : Int) * (2891573454942756286343965461278990407510114624053359 : Int) * (109025236372846820383925642508765600525731601598048570366176809338116747548277 : Int) = (44763415295055569424715615608448810809108649183110683734029471166405859375 : Int) * 5398394280346303544075329 * 20195863938610449388354366590562233721388975135561013 := rfl
  have hBridge23 : ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH3) = N3.frac (44763415295055569424715615608448810809108649183110683734029471166405859375) (109025236372846820383925642508765600525731601598048570366176809338116747548277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109025236372846820383925642508765600525731601598048570366176809338116747548277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (545126181864234101919628212543828002628658007990242851830884046690583737741385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 109025236372846820383925642508765600525731601598048570366176809338116747548277 + (44763415295055569424715615608448810809108649183110683734029471166405859375 : Int) * 5) * (545126181864234101919628212543828002628658007990242851830884046690583737741385 : Int) = (109249053449322098231049220586807844579777144843964123784846956693948776845152 : Int) * 5 * 109025236372846820383925642508765600525731601598048570366176809338116747548277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH3)) = N3.frac (109249053449322098231049220586807844579777144843964123784846956693948776845152) (545126181864234101919628212543828002628658007990242851830884046690583737741385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (545126181864234101919628212543828002628658007990242851830884046690583737741385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (545126181864234101919628212543828002628658007990242851830884046690583737741385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109249053449322098231049220586807844579777144843964123784846956693948776845152 : Int) * 545126181864234101919628212543828002628658007990242851830884046690583737741385 = (109249053449322098231049220586807844579777144843964123784846956693948776845152 : Int) * 545126181864234101919628212543828002628658007990242851830884046690583737741385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH3)) = q11EdgeS004G036082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082E2LogY ^ 2) 2 3 q11EdgeS004G036082E2LogH3 q11EdgeS004G036082E2LogH2 q11EdgeS004G036082E2LogH3_exact hBridge32
theorem q11EdgeS004G036082E2LogH1_exact : hsum (q11EdgeS004G036082E2LogY ^ 2) 1 5 = q11EdgeS004G036082E2LogH1 := by
  have hBridge1 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt2 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge6 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge8 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E2LogH1 = N3.frac (196525319927021525925057100264629589355681521664554635470106168594830146655015745851742749964011552711) (588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082E2LogH2 = N3.frac (109249053449322098231049220586807844579777144843964123784846956693948776845152) (545126181864234101919628212543828002628658007990242851830884046690583737741385) := rfl
  have hInt19 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (545126181864234101919628212543828002628658007990242851830884046690583737741385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15480642630239437890625 : Int) * (109249053449322098231049220586807844579777144843964123784846956693948776845152 : Int) * (588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133 : Int) = (338249110828176516277462343476210520735593619875908078389664522076865488902933355771872407427500000 : Int) * 5398394280346303544075329 * 545126181864234101919628212543828002628658007990242851830884046690583737741385 := rfl
  have hBridge23 : ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH2) = N3.frac (338249110828176516277462343476210520735593619875908078389664522076865488902933355771872407427500000) (588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133 + (338249110828176516277462343476210520735593619875908078389664522076865488902933355771872407427500000 : Int) * 3) * (588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133 : Int) = (196525319927021525925057100264629589355681521664554635470106168594830146655015745851742749964011552711 : Int) * 3 * 588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH2)) = N3.frac (196525319927021525925057100264629589355681521664554635470106168594830146655015745851742749964011552711) (588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196525319927021525925057100264629589355681521664554635470106168594830146655015745851742749964011552711 : Int) * 588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133 = (196525319927021525925057100264629589355681521664554635470106168594830146655015745851742749964011552711 : Int) * 588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH2)) = q11EdgeS004G036082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082E2LogY ^ 2) 1 4 q11EdgeS004G036082E2LogH2 q11EdgeS004G036082E2LogH1 q11EdgeS004G036082E2LogH2_exact hBridge32
theorem q11EdgeS004G036082E2LogH0_exact : hsum (q11EdgeS004G036082E2LogY ^ 2) 0 6 = q11EdgeS004G036082E2LogH0 := by
  have hBridge1 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt2 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge6 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge8 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E2LogH0 = N3.frac (3180327821161683853774628871887734913876032992841448322967090998101282889865421868770283350953153328083016922300260336512235132) (3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082E2LogH1 = N3.frac (196525319927021525925057100264629589355681521664554635470106168594830146655015745851742749964011552711) (588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133) := rfl
  have hInt19 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15480642630239437890625 : Int) * (196525319927021525925057100264629589355681521664554635470106168594830146655015745851742749964011552711 : Int) * (3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757 : Int) = (3042338245583693531220818444647273526058999635155857386229286844922122792169935409148970844649210586741918390774252840234375 : Int) * 5398394280346303544075329 * 588561212448580048226338913763460136504837784134036182175149512218259843498338437487912632669752158133 := rfl
  have hBridge23 : ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH1) = N3.frac (3042338245583693531220818444647273526058999635155857386229286844922122792169935409148970844649210586741918390774252840234375) (3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757 + (3042338245583693531220818444647273526058999635155857386229286844922122792169935409148970844649210586741918390774252840234375 : Int) * 1) * (3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757 : Int) = (3180327821161683853774628871887734913876032992841448322967090998101282889865421868770283350953153328083016922300260336512235132 : Int) * 1 * 3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH1)) = N3.frac (3180327821161683853774628871887734913876032992841448322967090998101282889865421868770283350953153328083016922300260336512235132) (3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3180327821161683853774628871887734913876032992841448322967090998101282889865421868770283350953153328083016922300260336512235132 : Int) * 3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757 = (3180327821161683853774628871887734913876032992841448322967090998101282889865421868770283350953153328083016922300260336512235132 : Int) * 3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082E2LogY ^ 2) * q11EdgeS004G036082E2LogH1)) = q11EdgeS004G036082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082E2LogY ^ 2) 0 5 q11EdgeS004G036082E2LogH1 q11EdgeS004G036082E2LogH0 q11EdgeS004G036082E2LogH1_exact hBridge32
theorem q11EdgeS004G036082E2LogP0_exact : (q11EdgeS004G036082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082E2LogP0 := by
  have hBridge1 : q11EdgeS004G036082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082E2LogP1_exact : (q11EdgeS004G036082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082E2LogP1 := by
  have hBridge1 : q11EdgeS004G036082E2LogP1 = N3.frac (15480642630239437890625) (5398394280346303544075329) := rfl
  have hBridge2 : q11EdgeS004G036082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt4 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge8 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge10 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15480642630239437890625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 1 * 5398394280346303544075329 := rfl
  have hBridge15 : (q11EdgeS004G036082E2LogP0 * (q11EdgeS004G036082E2LogY ^ 2)) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15480642630239437890625 : Int) * 5398394280346303544075329 = (15480642630239437890625 : Int) * 5398394280346303544075329 := rfl
  have hBridge19 : (q11EdgeS004G036082E2LogP0 * (q11EdgeS004G036082E2LogY ^ 2)) = q11EdgeS004G036082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E2LogY ^ 2) 0 q11EdgeS004G036082E2LogP0 q11EdgeS004G036082E2LogP1 q11EdgeS004G036082E2LogP0_exact hBridge19
theorem q11EdgeS004G036082E2LogP2_exact : (q11EdgeS004G036082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082E2LogP2 := by
  have hBridge1 : q11EdgeS004G036082E2LogP2 = N3.frac (239650296245186621733750635190966949462890625) (29142660806075684543079894070075373335337626458241) := rfl
  have hBridge2 : q11EdgeS004G036082E2LogP1 = N3.frac (15480642630239437890625) (5398394280346303544075329) := rfl
  have hBridge3 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt4 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge8 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge10 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge9.trans hBridge8
  have hInt11 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29142660806075684543079894070075373335337626458241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15480642630239437890625 : Int) * (15480642630239437890625 : Int) * (29142660806075684543079894070075373335337626458241 : Int) = (239650296245186621733750635190966949462890625 : Int) * 5398394280346303544075329 * 5398394280346303544075329 := rfl
  have hBridge15 : (q11EdgeS004G036082E2LogP1 * (q11EdgeS004G036082E2LogY ^ 2)) = N3.frac (239650296245186621733750635190966949462890625) (29142660806075684543079894070075373335337626458241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29142660806075684543079894070075373335337626458241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29142660806075684543079894070075373335337626458241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (239650296245186621733750635190966949462890625 : Int) * 29142660806075684543079894070075373335337626458241 = (239650296245186621733750635190966949462890625 : Int) * 29142660806075684543079894070075373335337626458241 := rfl
  have hBridge19 : (q11EdgeS004G036082E2LogP1 * (q11EdgeS004G036082E2LogY ^ 2)) = q11EdgeS004G036082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E2LogY ^ 2) 1 q11EdgeS004G036082E2LogP1 q11EdgeS004G036082E2LogP2 q11EdgeS004G036082E2LogP1_exact hBridge19
theorem q11EdgeS004G036082E2LogP3_exact : (q11EdgeS004G036082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082E2LogP3 := by
  have hBridge1 : q11EdgeS004G036082E2LogP3 = N3.frac (3709940592402746310137788435444260181236159232835829257965087890625) (157323573409591371405376107516256277814908516014500101538494674369576836289) := rfl
  have hBridge2 : q11EdgeS004G036082E2LogP2 = N3.frac (239650296245186621733750635190966949462890625) (29142660806075684543079894070075373335337626458241) := rfl
  have hBridge3 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt4 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge8 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge10 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge9.trans hBridge8
  have hInt11 : (29142660806075684543079894070075373335337626458241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (157323573409591371405376107516256277814908516014500101538494674369576836289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239650296245186621733750635190966949462890625 : Int) * (15480642630239437890625 : Int) * (157323573409591371405376107516256277814908516014500101538494674369576836289 : Int) = (3709940592402746310137788435444260181236159232835829257965087890625 : Int) * 29142660806075684543079894070075373335337626458241 * 5398394280346303544075329 := rfl
  have hBridge15 : (q11EdgeS004G036082E2LogP2 * (q11EdgeS004G036082E2LogY ^ 2)) = N3.frac (3709940592402746310137788435444260181236159232835829257965087890625) (157323573409591371405376107516256277814908516014500101538494674369576836289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (157323573409591371405376107516256277814908516014500101538494674369576836289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (157323573409591371405376107516256277814908516014500101538494674369576836289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3709940592402746310137788435444260181236159232835829257965087890625 : Int) * 157323573409591371405376107516256277814908516014500101538494674369576836289 = (3709940592402746310137788435444260181236159232835829257965087890625 : Int) * 157323573409591371405376107516256277814908516014500101538494674369576836289 := rfl
  have hBridge19 : (q11EdgeS004G036082E2LogP2 * (q11EdgeS004G036082E2LogY ^ 2)) = q11EdgeS004G036082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E2LogY ^ 2) 2 q11EdgeS004G036082E2LogP2 q11EdgeS004G036082E2LogP3 q11EdgeS004G036082E2LogP2_exact hBridge19
theorem q11EdgeS004G036082E2LogP4_exact : (q11EdgeS004G036082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082E2LogP4 := by
  have hBridge1 : q11EdgeS004G036082E2LogP4 = N3.frac (57432264490405709007583225304615811266541305359865300373942435845755971968173980712890625) (849294678857979867570474623035296012272493194998609209487950234081183035351137716432774361716814081) := rfl
  have hBridge2 : q11EdgeS004G036082E2LogP3 = N3.frac (3709940592402746310137788435444260181236159232835829257965087890625) (157323573409591371405376107516256277814908516014500101538494674369576836289) := rfl
  have hBridge3 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt4 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge8 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge10 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge9.trans hBridge8
  have hInt11 : (157323573409591371405376107516256277814908516014500101538494674369576836289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (849294678857979867570474623035296012272493194998609209487950234081183035351137716432774361716814081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3709940592402746310137788435444260181236159232835829257965087890625 : Int) * (15480642630239437890625 : Int) * (849294678857979867570474623035296012272493194998609209487950234081183035351137716432774361716814081 : Int) = (57432264490405709007583225304615811266541305359865300373942435845755971968173980712890625 : Int) * 157323573409591371405376107516256277814908516014500101538494674369576836289 * 5398394280346303544075329 := rfl
  have hBridge15 : (q11EdgeS004G036082E2LogP3 * (q11EdgeS004G036082E2LogY ^ 2)) = N3.frac (57432264490405709007583225304615811266541305359865300373942435845755971968173980712890625) (849294678857979867570474623035296012272493194998609209487950234081183035351137716432774361716814081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (849294678857979867570474623035296012272493194998609209487950234081183035351137716432774361716814081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (849294678857979867570474623035296012272493194998609209487950234081183035351137716432774361716814081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57432264490405709007583225304615811266541305359865300373942435845755971968173980712890625 : Int) * 849294678857979867570474623035296012272493194998609209487950234081183035351137716432774361716814081 = (57432264490405709007583225304615811266541305359865300373942435845755971968173980712890625 : Int) * 849294678857979867570474623035296012272493194998609209487950234081183035351137716432774361716814081 := rfl
  have hBridge19 : (q11EdgeS004G036082E2LogP3 * (q11EdgeS004G036082E2LogY ^ 2)) = q11EdgeS004G036082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E2LogY ^ 2) 3 q11EdgeS004G036082E2LogP3 q11EdgeS004G036082E2LogP4 q11EdgeS004G036082E2LogP3_exact hBridge19
theorem q11EdgeS004G036082E2LogP5_exact : (q11EdgeS004G036082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082E2LogP5 := by
  have hBridge1 : q11EdgeS004G036082E2LogP5 = N3.frac (889088362021361305121567704438763553260924957335462019821408367575518804781681326867328607477247714996337890625) (4584827536675469206700444521562897027922040394237074264907448356791285378172080711920828831325402766949891780533168951907649) := rfl
  have hBridge2 : q11EdgeS004G036082E2LogP4 = N3.frac (57432264490405709007583225304615811266541305359865300373942435845755971968173980712890625) (849294678857979867570474623035296012272493194998609209487950234081183035351137716432774361716814081) := rfl
  have hBridge3 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt4 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge8 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge10 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge9.trans hBridge8
  have hInt11 : (849294678857979867570474623035296012272493194998609209487950234081183035351137716432774361716814081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4584827536675469206700444521562897027922040394237074264907448356791285378172080711920828831325402766949891780533168951907649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57432264490405709007583225304615811266541305359865300373942435845755971968173980712890625 : Int) * (15480642630239437890625 : Int) * (4584827536675469206700444521562897027922040394237074264907448356791285378172080711920828831325402766949891780533168951907649 : Int) = (889088362021361305121567704438763553260924957335462019821408367575518804781681326867328607477247714996337890625 : Int) * 849294678857979867570474623035296012272493194998609209487950234081183035351137716432774361716814081 * 5398394280346303544075329 := rfl
  have hBridge15 : (q11EdgeS004G036082E2LogP4 * (q11EdgeS004G036082E2LogY ^ 2)) = N3.frac (889088362021361305121567704438763553260924957335462019821408367575518804781681326867328607477247714996337890625) (4584827536675469206700444521562897027922040394237074264907448356791285378172080711920828831325402766949891780533168951907649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4584827536675469206700444521562897027922040394237074264907448356791285378172080711920828831325402766949891780533168951907649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4584827536675469206700444521562897027922040394237074264907448356791285378172080711920828831325402766949891780533168951907649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (889088362021361305121567704438763553260924957335462019821408367575518804781681326867328607477247714996337890625 : Int) * 4584827536675469206700444521562897027922040394237074264907448356791285378172080711920828831325402766949891780533168951907649 = (889088362021361305121567704438763553260924957335462019821408367575518804781681326867328607477247714996337890625 : Int) * 4584827536675469206700444521562897027922040394237074264907448356791285378172080711920828831325402766949891780533168951907649 := rfl
  have hBridge19 : (q11EdgeS004G036082E2LogP4 * (q11EdgeS004G036082E2LogY ^ 2)) = q11EdgeS004G036082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E2LogY ^ 2) 4 q11EdgeS004G036082E2LogP4 q11EdgeS004G036082E2LogP5 q11EdgeS004G036082E2LogP4_exact hBridge19
theorem q11EdgeS004G036082E2LogP6_exact : (q11EdgeS004G036082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082E2LogP6 := by
  have hBridge1 : q11EdgeS004G036082E2LogP6 = N3.frac (13763659199157640232679009449855268467445291402434210266814020508264126112418950659784278535676882032845469439052976667881011962890625) (24750706750363085206692692816315938879827496595219647690063369313683602904626809142976832704530689855452118145106339479298522465379887493386307291521) := rfl
  have hBridge2 : q11EdgeS004G036082E2LogP5 = N3.frac (889088362021361305121567704438763553260924957335462019821408367575518804781681326867328607477247714996337890625) (4584827536675469206700444521562897027922040394237074264907448356791285378172080711920828831325402766949891780533168951907649) := rfl
  have hBridge3 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hInt4 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge8 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge10 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge9.trans hBridge8
  have hInt11 : (4584827536675469206700444521562897027922040394237074264907448356791285378172080711920828831325402766949891780533168951907649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24750706750363085206692692816315938879827496595219647690063369313683602904626809142976832704530689855452118145106339479298522465379887493386307291521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (889088362021361305121567704438763553260924957335462019821408367575518804781681326867328607477247714996337890625 : Int) * (15480642630239437890625 : Int) * (24750706750363085206692692816315938879827496595219647690063369313683602904626809142976832704530689855452118145106339479298522465379887493386307291521 : Int) = (13763659199157640232679009449855268467445291402434210266814020508264126112418950659784278535676882032845469439052976667881011962890625 : Int) * 4584827536675469206700444521562897027922040394237074264907448356791285378172080711920828831325402766949891780533168951907649 * 5398394280346303544075329 := rfl
  have hBridge15 : (q11EdgeS004G036082E2LogP5 * (q11EdgeS004G036082E2LogY ^ 2)) = N3.frac (13763659199157640232679009449855268467445291402434210266814020508264126112418950659784278535676882032845469439052976667881011962890625) (24750706750363085206692692816315938879827496595219647690063369313683602904626809142976832704530689855452118145106339479298522465379887493386307291521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24750706750363085206692692816315938879827496595219647690063369313683602904626809142976832704530689855452118145106339479298522465379887493386307291521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24750706750363085206692692816315938879827496595219647690063369313683602904626809142976832704530689855452118145106339479298522465379887493386307291521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13763659199157640232679009449855268467445291402434210266814020508264126112418950659784278535676882032845469439052976667881011962890625 : Int) * 24750706750363085206692692816315938879827496595219647690063369313683602904626809142976832704530689855452118145106339479298522465379887493386307291521 = (13763659199157640232679009449855268467445291402434210266814020508264126112418950659784278535676882032845469439052976667881011962890625 : Int) * 24750706750363085206692692816315938879827496595219647690063369313683602904626809142976832704530689855452118145106339479298522465379887493386307291521 := rfl
  have hBridge19 : (q11EdgeS004G036082E2LogP5 * (q11EdgeS004G036082E2LogY ^ 2)) = q11EdgeS004G036082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E2LogY ^ 2) 5 q11EdgeS004G036082E2LogP5 q11EdgeS004G036082E2LogP6 q11EdgeS004G036082E2LogP5_exact hBridge19
def q11EdgeS004G036082E2LogPositive : QI := ⟨((117871188979 : Rat) / 1099511627776), ((117871188981 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G036082E2LogPositive_exact : logPos q11EdgeS004G036082E2LogArgument q11EdgeS004G036082E2LogK = q11EdgeS004G036082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082E2LogArgument q11EdgeS004G036082E2LogK q11EdgeS004G036082E2LogDown q11EdgeS004G036082E2LogUp q11EdgeS004G036082E2LogY q11EdgeS004G036082E2LogH0 q11EdgeS004G036082E2LogP6 q11EdgeS004G036082E2LogPositive
    q11EdgeS004G036082E2LogDown_exact q11EdgeS004G036082E2LogUp_exact q11EdgeS004G036082E2LogY_exact q11EdgeS004G036082E2LogH0_exact q11EdgeS004G036082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082E2LogDown = N3.frac (1223932858401) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082E2LogUp = N3.frac (611966429201) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G036082E2LogY = N3.frac (124421230625) (2323444486177) := rfl
  have hBridge7 : q11EdgeS004G036082E2LogH0 = N3.frac (3180327821161683853774628871887734913876032992841448322967090998101282889865421868770283350953153328083016922300260336512235132) (3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757) := rfl
  have hBridge8 : q11EdgeS004G036082E2LogP6 = N3.frac (13763659199157640232679009449855268467445291402434210266814020508264126112418950659784278535676882032845469439052976667881011962890625) (24750706750363085206692692816315938879827496595219647690063369313683602904626809142976832704530689855452118145106339479298522465379887493386307291521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1223932858401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223932858400 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2323444486177 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2323444486176 rfl
  have hInt15 : (0 : Int) * 2323444486177 ≤ (124421230625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124421230625 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G036082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124421230625 : Int) * (3180327821161683853774628871887734913876032992841448322967090998101282889865421868770283350953153328083016922300260336512235132 : Int) * (7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989 : Int) = (395700301299861622183831875642927444828234413662434815850907913360121155548312129547185909955540103804403337635298396826728915492799317500 : Int) * 2323444486177 * 3177285482916100160243408053443087640349973993206292465580861711256360767073251933361134380108504117496275003909486083672000757 := rfl
  have hBridge21 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogH0) = N3.frac (395700301299861622183831875642927444828234413662434815850907913360121155548312129547185909955540103804403337635298396826728915492799317500) (7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (395700301299861622183831875642927444828234413662434815850907913360121155548312129547185909955540103804403337635298396826728915492799317500 : Int) * (7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989 : Int) = (791400602599723244367663751285854889656468827324869631701815826720242311096624259094371819911080207608806675270596793653457830985598635000 : Int) * 1 * 7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogH0)) = N3.frac (791400602599723244367663751285854889656468827324869631701815826720242311096624259094371819911080207608806675270596793653457830985598635000) (7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (24750706750363085206692692816315938879827496595219647690063369313683602904626809142976832704530689855452118145106339479298522465379887493386307291521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (57506893128114963916252573502145685652736134777076331281694250063600987885890741305142852791393197951128293045682897258504085257969863968181017230715438393805217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124421230625 : Int) * (13763659199157640232679009449855268467445291402434210266814020508264126112418950659784278535676882032845469439052976667881011962890625 : Int) * (57506893128114963916252573502145685652736134777076331281694250063600987885890741305142852791393197951128293045682897258504085257969863968181017230715438393805217 : Int) = (1712491415462295561120933696356996730859300906152596561997010029642210553447362936661515632436690629889584978062799791587167419493198394775390625 : Int) * 2323444486177 * 24750706750363085206692692816315938879827496595219647690063369313683602904626809142976832704530689855452118145106339479298522465379887493386307291521 := rfl
  have hBridge31 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogP6) = N3.frac (1712491415462295561120933696356996730859300906152596561997010029642210553447362936661515632436690629889584978062799791587167419493198394775390625) (57506893128114963916252573502145685652736134777076331281694250063600987885890741305142852791393197951128293045682897258504085257969863968181017230715438393805217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2323444486177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (124421230625 : Int) * (124421230625 : Int) * (5398394280346303544075329 : Int) = (15480642630239437890625 : Int) * 2323444486177 * 2323444486177 := rfl
  have hBridge36 : (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) = N3.frac (15480642630239437890625) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G036082E2LogY ^ 2) = (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogY) := pow_two q11EdgeS004G036082E2LogY
  have hBridge38 : (q11EdgeS004G036082E2LogY ^ 2) = N3.frac (15480642630239437890625) (5398394280346303544075329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5398394280346303544075329 - (15480642630239437890625 : Int) * 1) * (5398394280346303544075329 : Int) = (5382913637716064106184704 : Int) * 1 * 5398394280346303544075329 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G036082E2LogY ^ 2)) = N3.frac (5382913637716064106184704) (5398394280346303544075329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (57506893128114963916252573502145685652736134777076331281694250063600987885890741305142852791393197951128293045682897258504085257969863968181017230715438393805217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5398394280346303544075329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57341984154249755365937034681094351718628967275984540270122922692858640953071873450092738511469625634354995006888428935113202070014658112541547387958054818414592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5382913637716064106184704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1712491415462295561120933696356996730859300906152596561997010029642210553447362936661515632436690629889584978062799791587167419493198394775390625 : Int) * 5398394280346303544075329 * (57341984154249755365937034681094351718628967275984540270122922692858640953071873450092738511469625634354995006888428935113202070014658112541547387958054818414592 : Int) = (1712491415462295561120933696356996730859300906152596561997010029642210553447362936661515632436690629889584978062799791587167419493198394775390625 : Int) * 57506893128114963916252573502145685652736134777076331281694250063600987885890741305142852791393197951128293045682897258504085257969863968181017230715438393805217 * (5382913637716064106184704 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogP6) / ((1 : Rat) - (q11EdgeS004G036082E2LogY ^ 2))) = N3.frac (1712491415462295561120933696356996730859300906152596561997010029642210553447362936661515632436690629889584978062799791587167419493198394775390625) (57341984154249755365937034681094351718628967275984540270122922692858640953071873450092738511469625634354995006888428935113202070014658112541547387958054818414592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (57341984154249755365937034681094351718628967275984540270122922692858640953071873450092738511469625634354995006888428935113202070014658112541547387958054818414592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (28670992077124877682968517340547175859314483637992270135061461346429320476535936725046369255734812817177497503444214467556601035007329056270773693979027409207296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1712491415462295561120933696356996730859300906152596561997010029642210553447362936661515632436690629889584978062799791587167419493198394775390625 : Int) * (28670992077124877682968517340547175859314483637992270135061461346429320476535936725046369255734812817177497503444214467556601035007329056270773693979027409207296 : Int) = (1712491415462295561120933696356996730859300906152596561997010029642210553447362936661515632436690629889584978062799791587167419493198394775390625 : Int) * 1 * 57341984154249755365937034681094351718628967275984540270122922692858640953071873450092738511469625634354995006888428935113202070014658112541547387958054818414592 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogP6) / ((1 : Rat) - (q11EdgeS004G036082E2LogY ^ 2)))) = N3.frac (1712491415462295561120933696356996730859300906152596561997010029642210553447362936661515632436690629889584978062799791587167419493198394775390625) (28670992077124877682968517340547175859314483637992270135061461346429320476535936725046369255734812817177497503444214467556601035007329056270773693979027409207296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G036082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G036082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G036082E2LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G036082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((611966429201 : Int) * 1099511627776 - (1223932858401 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G036082E2LogUp - q11EdgeS004G036082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1223932858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1223932858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1223932858401 : Int) = (1 : Int) * 1099511627776 * (1223932858401 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G036082E2LogUp - q11EdgeS004G036082E2LogDown) / q11EdgeS004G036082E2LogDown) = N3.frac (1) (1223932858401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (28670992077124877682968517340547175859314483637992270135061461346429320476535936725046369255734812817177497503444214467556601035007329056270773693979027409207296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((791400602599723244367663751285854889656468827324869631701815826720242311096624259094371819911080207608806675270596793653457830985598635000 : Int) * 28670992077124877682968517340547175859314483637992270135061461346429320476535936725046369255734812817177497503444214467556601035007329056270773693979027409207296 - (1712491415462295561120933696356996730859300906152596561997010029642210553447362936661515632436690629889584978062799791587167419493198394775390625 : Int) * 7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989) * (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Int) = (64546077221678168123546754175964951797297426403031220276335993431656198810324961786327303436938578455841781171788845864265800679688166194915335425567941842236875 : Int) * 7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989 * 28670992077124877682968517340547175859314483637992270135061461346429320476535936725046369255734812817177497503444214467556601035007329056270773693979027409207296 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogP6) / ((1 : Rat) - (q11EdgeS004G036082E2LogY ^ 2))))) = N3.frac (64546077221678168123546754175964951797297426403031220276335993431656198810324961786327303436938578455841781171788845864265800679688166194915335425567941842236875) (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G036082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((64546077221678168123546754175964951797297426403031220276335993431656198810324961786327303436938578455841781171788845864265800679688166194915335425567941842236875 : Int) * 1 + (0 : Int) * 602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216) * (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Int) = (64546077221678168123546754175964951797297426403031220276335993431656198810324961786327303436938578455841781171788845864265800679688166194915335425567941842236875 : Int) * 602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogP6) / ((1 : Rat) - (q11EdgeS004G036082E2LogY ^ 2))))) + ((q11EdgeS004G036082E2LogK : Rat) * L2.lo)) = N3.frac (64546077221678168123546754175964951797297426403031220276335993431656198810324961786327303436938578455841781171788845864265800679688166194915335425567941842236875) (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (28670992077124877682968517340547175859314483637992270135061461346429320476535936725046369255734812817177497503444214467556601035007329056270773693979027409207296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((791400602599723244367663751285854889656468827324869631701815826720242311096624259094371819911080207608806675270596793653457830985598635000 : Int) * 28670992077124877682968517340547175859314483637992270135061461346429320476535936725046369255734812817177497503444214467556601035007329056270773693979027409207296 + (1712491415462295561120933696356996730859300906152596561997010029642210553447362936661515632436690629889584978062799791587167419493198394775390625 : Int) * 7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989) * (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Int) = (64546077221678240048186203592378518876512673396893916366974051840711802684746206759170548226181918239498343512795301226834879317279412855946954139900522408643125 : Int) * 7382246436291639648417412587983418518245324697100507086454711696554928079575453418428732714373052758784221512169964559893423828249420035989 * 28670992077124877682968517340547175859314483637992270135061461346429320476535936725046369255734812817177497503444214467556601035007329056270773693979027409207296 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogP6) / ((1 : Rat) - (q11EdgeS004G036082E2LogY ^ 2))))) = N3.frac (64546077221678240048186203592378518876512673396893916366974051840711802684746206759170548226181918239498343512795301226834879317279412855946954139900522408643125) (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1223932858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((64546077221678240048186203592378518876512673396893916366974051840711802684746206759170548226181918239498343512795301226834879317279412855946954139900522408643125 : Int) * 1223932858401 + (1 : Int) * 602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216) * (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Int) = (64546077222170171308538360913038606734507572870366218119277726549445308334345230731544403768430999423924351883105674976991906828020300727369765368767080826341941 : Int) * 602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 * 1223932858401 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogP6) / ((1 : Rat) - (q11EdgeS004G036082E2LogY ^ 2))))) + ((q11EdgeS004G036082E2LogUp - q11EdgeS004G036082E2LogDown) / q11EdgeS004G036082E2LogDown)) = N3.frac (64546077222170171308538360913038606734507572870366218119277726549445308334345230731544403768430999423924351883105674976991906828020300727369765368767080826341941) (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G036082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((64546077222170171308538360913038606734507572870366218119277726549445308334345230731544403768430999423924351883105674976991906828020300727369765368767080826341941 : Int) * 1 + (0 : Int) * 602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216) * (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Int) = (64546077222170171308538360913038606734507572870366218119277726549445308334345230731544403768430999423924351883105674976991906828020300727369765368767080826341941 : Int) * 602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogP6) / ((1 : Rat) - (q11EdgeS004G036082E2LogY ^ 2))))) + ((q11EdgeS004G036082E2LogUp - q11EdgeS004G036082E2LogDown) / q11EdgeS004G036082E2LogDown)) + ((q11EdgeS004G036082E2LogK : Rat) * L2.hi)) = N3.frac (64546077222170171308538360913038606734507572870366218119277726549445308334345230731544403768430999423924351883105674976991906828020300727369765368767080826341941) (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (117871188979 : Int) * 602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 ≤ (64546077221678168123546754175964951797297426403031220276335993431656198810324961786327303436938578455841781171788845864265800679688166194915335425567941842236875 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 460596020542410258199981721633781518015021384729810024095992725658317016152464087969808041376957454594494761298286371950529358379444635642824485760793640788033536 rfl
  have hInt114 : (64546077221678168123546754175964951797297426403031220276335993431656198810324961786327303436938578455841781171788845864265800679688166194915335425567941842236875 : Int) * 1099511627776 < ((117871188979 : Int)+1) * 602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141494813077212173142357142517709175030582771668027648740297962616698713854790583256165712993473614566232686274042131868159263355709274538861761812765934805319679 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogP6) / ((1 : Rat) - (q11EdgeS004G036082E2LogY ^ 2))))) + ((q11EdgeS004G036082E2LogK : Rat) * L2.lo))) = N3.frac (117871188979) 1099511627776 := root129_rdn_cert (117871188979 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((117871188981 : Int)-1) * 602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 < (64546077222170171308538360913038606734507572870366218119277726549445308334345230731544403768430999423924351883105674976991906828020300727369765368767080826341941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399468409723885803235145244299958039452296719318286123922573392424371765718165971933775261030027449808356275922264636134667683911881692850178763522254173462593535 rfl
  have hInt118 : (64546077222170171308538360913038606734507572870366218119277726549445308334345230731544403768430999423924351883105674976991906828020300727369765368767080826341941 : Int) * 1099511627776 ≤ (117871188981 : Int) * 602090833619622431342338864151490693045604156397837672836290688275015730007254671225973754370431069160727447572328503818688621735153910181686247573559575593353216 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202622423895736628107193619851532653593307437079551548913717295850643964289088699292198493340403619352371171650063867684020937823272217331507484051305402130759680 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogP6) / ((1 : Rat) - (q11EdgeS004G036082E2LogY ^ 2))))) + ((q11EdgeS004G036082E2LogUp - q11EdgeS004G036082E2LogDown) / q11EdgeS004G036082E2LogDown)) + ((q11EdgeS004G036082E2LogK : Rat) * L2.hi))) = N3.frac (117871188981) 1099511627776 := root129_rup_cert (117871188981 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G036082E2LogPositive.lo = N3.frac (117871188979) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G036082E2LogPositive.hi = N3.frac (117871188981) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (117871188979 : Int) * 1099511627776 = (117871188979 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogP6) / ((1 : Rat) - (q11EdgeS004G036082E2LogY ^ 2))))) + ((q11EdgeS004G036082E2LogK : Rat) * L2.lo))) = q11EdgeS004G036082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (117871188981 : Int) * 1099511627776 = (117871188981 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082E2LogY * q11EdgeS004G036082E2LogP6) / ((1 : Rat) - (q11EdgeS004G036082E2LogY ^ 2))))) + ((q11EdgeS004G036082E2LogUp - q11EdgeS004G036082E2LogDown) / q11EdgeS004G036082E2LogDown)) + ((q11EdgeS004G036082E2LogK : Rat) * L2.hi))) = q11EdgeS004G036082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G036082E2LogValue : QI := ⟨((117871188979 : Rat) / 1099511627776), ((117871188981 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G036082E2LogValue_exact : logI q11EdgeS004G036082E2LogArgument = q11EdgeS004G036082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082E2LogArgument q11EdgeS004G036082E2LogK q11EdgeS004G036082E2LogPositive q11EdgeS004G036082E2LogValue q11EdgeS004G036082E2LogK_exact q11EdgeS004G036082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082E2LogArgument = N3.frac (11865111000211315056766756922564) (10658940496639607161570594140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10658940496639607161570594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10658940496639607161570594140624 rfl
  have hInt7 : (0 : Int) * 10658940496639607161570594140625 < (11865111000211315056766756922564 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11865111000211315056766756922563 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082E2LogPositive.lo = N3.frac (117871188979) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G036082E2LogPositive.hi = N3.frac (117871188981) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G036082E2LogValue.lo = N3.frac (117871188979) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G036082E2LogValue.hi = N3.frac (117871188981) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (117871188979 : Int) * 1099511627776 = (117871188979 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G036082E2LogPositive.lo = q11EdgeS004G036082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (117871188981 : Int) * 1099511627776 = (117871188981 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G036082E2LogPositive.hi = q11EdgeS004G036082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082E2AtanMagnitude : Rat := ((462285316183129 : Rat) / 1659087109375000)
def q11EdgeS004G036082E2AtanReduced : Rat := ((462285316183129 : Rat) / 1659087109375000)
def q11EdgeS004G036082E2AtanRatio : Rat := ((190054155357516 : Rat) / 7098633753683129)
def q11EdgeS004G036082E2AtanDown : Rat := ((14718800897 : Rat) / 549755813888)
def q11EdgeS004G036082E2AtanUp : Rat := ((29437601795 : Rat) / 1099511627776)
def q11EdgeS004G036082E2AtanIndex : Nat := 1
theorem q11EdgeS004G036082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082E2AtanArgument = q11EdgeS004G036082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082E2AtanArgument = N3.frac (-462285316183129) (1659087109375000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1659087109375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1659087109374999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-462285316183129 : Int) * 1 < (0 : Int) * 1659087109375000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462285316183128 rfl
  have hBridge6 : q11EdgeS004G036082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G036082E2AtanArgument) = N3.frac (462285316183129) (1659087109375000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-462285316183129) (1659087109375000))
  have hBridge8 : q11EdgeS004G036082E2AtanMagnitude = N3.frac (462285316183129) (1659087109375000) := rfl
  have hInt9 : (1659087109375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1659087109375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (462285316183129 : Int) * 1659087109375000 = (462285316183129 : Int) * 1659087109375000 := rfl
  have hBridge12 : (-q11EdgeS004G036082E2AtanArgument) = q11EdgeS004G036082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G036082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082E2AtanMagnitude = q11EdgeS004G036082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G036082E2AtanMagnitude = N3.frac (462285316183129) (1659087109375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1659087109375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1659087109374999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (462285316183129 : Int) * 1 ≤ (1 : Int) * 1659087109375000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1196801793191871 rfl
  have hBridge6 : q11EdgeS004G036082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082E2AtanReduced = N3.frac (462285316183129) (1659087109375000) := rfl
  have hInt8 : (1659087109375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1659087109375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (462285316183129 : Int) * 1659087109375000 = (462285316183129 : Int) * 1659087109375000 := rfl
  have hBridge11 : q11EdgeS004G036082E2AtanMagnitude = q11EdgeS004G036082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082E2AtanIndex_exact : atIdx q11EdgeS004G036082E2AtanReduced = q11EdgeS004G036082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G036082E2AtanReduced = N3.frac (462285316183129) (1659087109375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1659087109375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1659087109374999 rfl
  have hInt12 : (1 : Int) * 1659087109375000 ≤ (462285316183129 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2039195420090032 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1659087109375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1659087109374999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (462285316183129 : Int) * 8 < (3 : Int) * 1659087109375000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278978798659967 rfl
  have hBridge25 : q11EdgeS004G036082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G036082E2AtanIndex]
theorem q11EdgeS004G036082E2AtanRatio_exact : (q11EdgeS004G036082E2AtanReduced - (q11EdgeS004G036082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082E2AtanReduced * ((q11EdgeS004G036082E2AtanIndex : Rat) / 4)) = q11EdgeS004G036082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G036082E2AtanReduced = N3.frac (462285316183129) (1659087109375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G036082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G036082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G036082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1659087109375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1659087109375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((462285316183129 : Int) * 4 - (1 : Int) * 1659087109375000) * (1659087109375000 : Int) = (47513538839379 : Int) * 1659087109375000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G036082E2AtanReduced - ((q11EdgeS004G036082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (47513538839379) (1659087109375000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1659087109375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (462285316183129 : Int) * (1 : Int) * (6636348437500000 : Int) = (462285316183129 : Int) * 1659087109375000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G036082E2AtanReduced * ((q11EdgeS004G036082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (462285316183129) (6636348437500000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6636348437500000 + (462285316183129 : Int) * 1) * (6636348437500000 : Int) = (7098633753683129 : Int) * 1 * 6636348437500000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082E2AtanReduced * ((q11EdgeS004G036082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7098633753683129) (6636348437500000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1659087109375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7098633753683129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7098633753683129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (47513538839379 : Int) * 6636348437500000 * (7098633753683129 : Int) = (190054155357516 : Int) * 1659087109375000 * (7098633753683129 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082E2AtanReduced - ((q11EdgeS004G036082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082E2AtanReduced * ((q11EdgeS004G036082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (190054155357516) (7098633753683129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082E2AtanRatio = N3.frac (190054155357516) (7098633753683129) := rfl
  have hInt35 : (7098633753683129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7098633753683129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (190054155357516 : Int) * 7098633753683129 = (190054155357516 : Int) * 7098633753683129 := rfl
  have hBridge38 : ((q11EdgeS004G036082E2AtanReduced - ((q11EdgeS004G036082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082E2AtanReduced * ((q11EdgeS004G036082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082E2AtanDown_exact : rdn q11EdgeS004G036082E2AtanRatio = q11EdgeS004G036082E2AtanDown := by
  have hBridge1 : q11EdgeS004G036082E2AtanRatio = N3.frac (190054155357516) (7098633753683129) := rfl
  have hInt2 : 0 < (7098633753683129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29437601794 : Int) * 7098633753683129 ≤ (190054155357516 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363776038030990 rfl
  have hInt4 : (190054155357516 : Int) * 1099511627776 < ((29437601794 : Int)+1) * 7098633753683129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6734857715652138 rfl
  have hBridge5 : (rdn q11EdgeS004G036082E2AtanRatio) = N3.frac (29437601794) 1099511627776 := root129_rdn_cert (29437601794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29437601794 : Int) * 549755813888 = (14718800897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082E2AtanRatio) = q11EdgeS004G036082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082E2AtanUp_exact : rup q11EdgeS004G036082E2AtanRatio = q11EdgeS004G036082E2AtanUp := by
  have hBridge1 : q11EdgeS004G036082E2AtanRatio = N3.frac (190054155357516) (7098633753683129) := rfl
  have hInt2 : 0 < (7098633753683129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29437601795 : Int)-1) * 7098633753683129 < (190054155357516 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363776038030989 rfl
  have hInt4 : (190054155357516 : Int) * 1099511627776 ≤ (29437601795 : Int) * 7098633753683129 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6734857715652139 rfl
  have hBridge5 : (rup q11EdgeS004G036082E2AtanRatio) = N3.frac (29437601795) 1099511627776 := root129_rup_cert (29437601795 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082E2AtanUp = N3.frac (29437601795) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29437601795 : Int) * 1099511627776 = (29437601795 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082E2AtanRatio) = q11EdgeS004G036082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082E2AtanH0 : Rat := ((8735702007930040615382261321786169022163307004015069012721814902984739982110453138797139248586860001485245478370026186437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G036082E2AtanH1 : Rat := ((9632830142695969666901131494049903461395900606856082041695346627408670716138690626312347746885947 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G036082E2AtanH2 : Rat := ((19121850768742043242315841320819488347176082351713069629527824176036861637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G036082E2AtanH3 : Rat := ((9038002658178513858130644473023271660122359181375 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G036082E2AtanH4 : Rat := ((3322596216041620478400503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G036082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082E2AtanP1 : Rat := ((216643099845528004609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G036082E2AtanP2 : Rat := ((46934232710679416134477693160077125242881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G036082E2AtanP3 : Rat := ((10167977663312967238599072121444295397690246855377156412438529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G036082E2AtanP4 : Rat := ((2202822200140209694025471016441858766230728127578908510086089133091009453241180161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G036082E2AtanP5 : Rat := ((477226229846921122016478568552839173789989364259224252475488401310319832499424719892930088158607362049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G036082E2AtanP6 : Rat := ((103387769761631429351750261979179566343757594446496060573682572416282685836474436007649015040501828005596091792588203683841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G036082E2AtanH6_exact : hsum (-q11EdgeS004G036082E2AtanDown ^ 2) 6 0 = q11EdgeS004G036082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14718800897 : Int) * (14718800897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2AtanDown ^ 2) = (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) := pow_two q11EdgeS004G036082E2AtanDown
  have hBridge8 : (q11EdgeS004G036082E2AtanDown ^ 2) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E2AtanDown ^ 2)) = N3.frac (-216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082E2AtanH5_exact : hsum (-q11EdgeS004G036082E2AtanDown ^ 2) 5 1 = q11EdgeS004G036082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14718800897 : Int) * (14718800897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2AtanDown ^ 2) = (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) := pow_two q11EdgeS004G036082E2AtanDown
  have hBridge8 : (q11EdgeS004G036082E2AtanDown ^ 2) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E2AtanDown ^ 2)) = N3.frac (-216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-216643099845528004609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH6)) = q11EdgeS004G036082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082E2AtanDown ^ 2) 5 0 q11EdgeS004G036082E2AtanH6 q11EdgeS004G036082E2AtanH5 q11EdgeS004G036082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_304bce40e5c9dfe5 : q11EdgeS004G036082E2AtanH4 = N3.frac (3322596216041620478400503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanH4_exact : hsum (-q11EdgeS004G036082E2AtanDown ^ 2) 4 2 = q11EdgeS004G036082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14718800897 : Int) * (14718800897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2AtanDown ^ 2) = (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) := pow_two q11EdgeS004G036082E2AtanDown
  have hBridge8 : (q11EdgeS004G036082E2AtanDown ^ 2) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E2AtanDown ^ 2)) = N3.frac (-216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E2AtanH4 = N3.frac (3322596216041620478400503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_304bce40e5c9dfe5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-216643099845528004609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-216643099845528004609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH5) = N3.frac (-216643099845528004609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-216643099845528004609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322596216041620478400503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH5)) = N3.frac (3322596216041620478400503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322596216041620478400503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322596216041620478400503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH5)) = q11EdgeS004G036082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082E2AtanDown ^ 2) 4 1 q11EdgeS004G036082E2AtanH5 q11EdgeS004G036082E2AtanH4 q11EdgeS004G036082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_33964ae60a9ace2b : q11EdgeS004G036082E2AtanH3 = N3.frac (9038002658178513858130644473023271660122359181375) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanH3_exact : hsum (-q11EdgeS004G036082E2AtanDown ^ 2) 3 3 = q11EdgeS004G036082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14718800897 : Int) * (14718800897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2AtanDown ^ 2) = (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) := pow_two q11EdgeS004G036082E2AtanDown
  have hBridge8 : (q11EdgeS004G036082E2AtanDown ^ 2) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E2AtanDown ^ 2)) = N3.frac (-216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E2AtanH3 = N3.frac (9038002658178513858130644473023271660122359181375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_33964ae60a9ace2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082E2AtanH4 = N3.frac (3322596216041620478400503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_304bce40e5c9dfe5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-216643099845528004609 : Int) * (3322596216041620478400503 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-719817543778278322093632772675646285531918327 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH4) = N3.frac (-719817543778278322093632772675646285531918327) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-719817543778278322093632772675646285531918327 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038002658178513858130644473023271660122359181375 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH4)) = N3.frac (9038002658178513858130644473023271660122359181375) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038002658178513858130644473023271660122359181375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038002658178513858130644473023271660122359181375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH4)) = q11EdgeS004G036082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082E2AtanDown ^ 2) 3 2 q11EdgeS004G036082E2AtanH4 q11EdgeS004G036082E2AtanH3 q11EdgeS004G036082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_863fb0dd5e9e800a : q11EdgeS004G036082E2AtanH2 = N3.frac (19121850768742043242315841320819488347176082351713069629527824176036861637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanH2_exact : hsum (-q11EdgeS004G036082E2AtanDown ^ 2) 2 4 = q11EdgeS004G036082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14718800897 : Int) * (14718800897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2AtanDown ^ 2) = (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) := pow_two q11EdgeS004G036082E2AtanDown
  have hBridge8 : (q11EdgeS004G036082E2AtanDown ^ 2) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E2AtanDown ^ 2)) = N3.frac (-216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E2AtanH2 = N3.frac (19121850768742043242315841320819488347176082351713069629527824176036861637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_863fb0dd5e9e800a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082E2AtanH3 = N3.frac (9038002658178513858130644473023271660122359181375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_33964ae60a9ace2b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-216643099845528004609 : Int) * (9038002658178513858130644473023271660122359181375 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1958020912279915290660385882485241403678343828648380276538594466957375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH3) = N3.frac (-1958020912279915290660385882485241403678343828648380276538594466957375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1958020912279915290660385882485241403678343828648380276538594466957375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19121850768742043242315841320819488347176082351713069629527824176036861637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH3)) = N3.frac (19121850768742043242315841320819488347176082351713069629527824176036861637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19121850768742043242315841320819488347176082351713069629527824176036861637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19121850768742043242315841320819488347176082351713069629527824176036861637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH3)) = q11EdgeS004G036082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082E2AtanDown ^ 2) 2 3 q11EdgeS004G036082E2AtanH3 q11EdgeS004G036082E2AtanH2 q11EdgeS004G036082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ff3a154fc0f2773e : q11EdgeS004G036082E2AtanH1 = N3.frac (9632830142695969666901131494049903461395900606856082041695346627408670716138690626312347746885947) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanH1_exact : hsum (-q11EdgeS004G036082E2AtanDown ^ 2) 1 5 = q11EdgeS004G036082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14718800897 : Int) * (14718800897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2AtanDown ^ 2) = (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) := pow_two q11EdgeS004G036082E2AtanDown
  have hBridge8 : (q11EdgeS004G036082E2AtanDown ^ 2) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E2AtanDown ^ 2)) = N3.frac (-216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E2AtanH1 = N3.frac (9632830142695969666901131494049903461395900606856082041695346627408670716138690626312347746885947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ff3a154fc0f2773e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082E2AtanH2 = N3.frac (19121850768742043242315841320819488347176082351713069629527824176036861637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_863fb0dd5e9e800a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-216643099845528004609 : Int) * (19121850768742043242315841320819488347176082351713069629527824176036861637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4142617025323868904532844332255493159270187370222447714157501632984687285683730236563231284933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH2) = N3.frac (-4142617025323868904532844332255493159270187370222447714157501632984687285683730236563231284933) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4142617025323868904532844332255493159270187370222447714157501632984687285683730236563231284933 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632830142695969666901131494049903461395900606856082041695346627408670716138690626312347746885947 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH2)) = N3.frac (9632830142695969666901131494049903461395900606856082041695346627408670716138690626312347746885947) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632830142695969666901131494049903461395900606856082041695346627408670716138690626312347746885947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632830142695969666901131494049903461395900606856082041695346627408670716138690626312347746885947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH2)) = q11EdgeS004G036082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082E2AtanDown ^ 2) 1 4 q11EdgeS004G036082E2AtanH2 q11EdgeS004G036082E2AtanH1 q11EdgeS004G036082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_68e1c9afbc78be11 : q11EdgeS004G036082E2AtanH0 = N3.frac (8735702007930040615382261321786169022163307004015069012721814902984739982110453138797139248586860001485245478370026186437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanH0_exact : hsum (-q11EdgeS004G036082E2AtanDown ^ 2) 0 6 = q11EdgeS004G036082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14718800897 : Int) * (14718800897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E2AtanDown ^ 2) = (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) := pow_two q11EdgeS004G036082E2AtanDown
  have hBridge8 : (q11EdgeS004G036082E2AtanDown ^ 2) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E2AtanDown ^ 2)) = N3.frac (-216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E2AtanH0 = N3.frac (8735702007930040615382261321786169022163307004015069012721814902984739982110453138797139248586860001485245478370026186437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68e1c9afbc78be11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082E2AtanH1 = N3.frac (9632830142695969666901131494049903461395900606856082041695346627408670716138690626312347746885947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ff3a154fc0f2773e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-216643099845528004609 : Int) * (9632830142695969666901131494049903461395900606856082041695346627408670716138690626312347746885947 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2086886182399094732738610821678775251175976603348440362398642340791277936768286390088436096418891020032344760413329723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH1) = N3.frac (-2086886182399094732738610821678775251175976603348440362398642340791277936768286390088436096418891020032344760413329723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2086886182399094732738610821678775251175976603348440362398642340791277936768286390088436096418891020032344760413329723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735702007930040615382261321786169022163307004015069012721814902984739982110453138797139248586860001485245478370026186437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH1)) = N3.frac (8735702007930040615382261321786169022163307004015069012721814902984739982110453138797139248586860001485245478370026186437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735702007930040615382261321786169022163307004015069012721814902984739982110453138797139248586860001485245478370026186437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735702007930040615382261321786169022163307004015069012721814902984739982110453138797139248586860001485245478370026186437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082E2AtanDown ^ 2)) * q11EdgeS004G036082E2AtanH1)) = q11EdgeS004G036082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082E2AtanDown ^ 2) 0 5 q11EdgeS004G036082E2AtanH1 q11EdgeS004G036082E2AtanH0 q11EdgeS004G036082E2AtanH1_exact hBridge33
theorem q11EdgeS004G036082E2AtanP0_exact : (q11EdgeS004G036082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G036082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_95a7cf5cf1f00d1a : q11EdgeS004G036082E2AtanP1 = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanP1_exact : (q11EdgeS004G036082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G036082E2AtanP1 = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_95a7cf5cf1f00d1a
  have hBridge2 : q11EdgeS004G036082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14718800897 : Int) * (14718800897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E2AtanDown ^ 2) = (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) := pow_two q11EdgeS004G036082E2AtanDown
  have hBridge10 : (q11EdgeS004G036082E2AtanDown ^ 2) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (216643099845528004609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E2AtanP0 * (q11EdgeS004G036082E2AtanDown ^ 2)) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216643099845528004609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (216643099845528004609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082E2AtanP0 * (q11EdgeS004G036082E2AtanDown ^ 2)) = q11EdgeS004G036082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E2AtanDown ^ 2) 0 q11EdgeS004G036082E2AtanP0 q11EdgeS004G036082E2AtanP1 q11EdgeS004G036082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a36712eb95c20906 : q11EdgeS004G036082E2AtanP2 = N3.frac (46934232710679416134477693160077125242881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanP2_exact : (q11EdgeS004G036082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G036082E2AtanP2 = N3.frac (46934232710679416134477693160077125242881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a36712eb95c20906
  have hBridge2 : q11EdgeS004G036082E2AtanP1 = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_95a7cf5cf1f00d1a
  have hBridge3 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14718800897 : Int) * (14718800897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E2AtanDown ^ 2) = (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) := pow_two q11EdgeS004G036082E2AtanDown
  have hBridge10 : (q11EdgeS004G036082E2AtanDown ^ 2) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216643099845528004609 : Int) * (216643099845528004609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (46934232710679416134477693160077125242881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E2AtanP1 * (q11EdgeS004G036082E2AtanDown ^ 2)) = N3.frac (46934232710679416134477693160077125242881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46934232710679416134477693160077125242881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (46934232710679416134477693160077125242881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082E2AtanP1 * (q11EdgeS004G036082E2AtanDown ^ 2)) = q11EdgeS004G036082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E2AtanDown ^ 2) 1 q11EdgeS004G036082E2AtanP1 q11EdgeS004G036082E2AtanP2 q11EdgeS004G036082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5a26fda2e40eee0f : q11EdgeS004G036082E2AtanP3 = N3.frac (10167977663312967238599072121444295397690246855377156412438529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanP3_exact : (q11EdgeS004G036082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G036082E2AtanP3 = N3.frac (10167977663312967238599072121444295397690246855377156412438529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a26fda2e40eee0f
  have hBridge2 : q11EdgeS004G036082E2AtanP2 = N3.frac (46934232710679416134477693160077125242881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a36712eb95c20906
  have hBridge3 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14718800897 : Int) * (14718800897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E2AtanDown ^ 2) = (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) := pow_two q11EdgeS004G036082E2AtanDown
  have hBridge10 : (q11EdgeS004G036082E2AtanDown ^ 2) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46934232710679416134477693160077125242881 : Int) * (216643099845528004609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10167977663312967238599072121444295397690246855377156412438529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E2AtanP2 * (q11EdgeS004G036082E2AtanDown ^ 2)) = N3.frac (10167977663312967238599072121444295397690246855377156412438529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10167977663312967238599072121444295397690246855377156412438529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10167977663312967238599072121444295397690246855377156412438529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082E2AtanP2 * (q11EdgeS004G036082E2AtanDown ^ 2)) = q11EdgeS004G036082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E2AtanDown ^ 2) 2 q11EdgeS004G036082E2AtanP2 q11EdgeS004G036082E2AtanP3 q11EdgeS004G036082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a50274e4be299f70 : q11EdgeS004G036082E2AtanP4 = N3.frac (2202822200140209694025471016441858766230728127578908510086089133091009453241180161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanP4_exact : (q11EdgeS004G036082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G036082E2AtanP4 = N3.frac (2202822200140209694025471016441858766230728127578908510086089133091009453241180161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a50274e4be299f70
  have hBridge2 : q11EdgeS004G036082E2AtanP3 = N3.frac (10167977663312967238599072121444295397690246855377156412438529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a26fda2e40eee0f
  have hBridge3 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14718800897 : Int) * (14718800897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E2AtanDown ^ 2) = (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) := pow_two q11EdgeS004G036082E2AtanDown
  have hBridge10 : (q11EdgeS004G036082E2AtanDown ^ 2) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10167977663312967238599072121444295397690246855377156412438529 : Int) * (216643099845528004609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2202822200140209694025471016441858766230728127578908510086089133091009453241180161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E2AtanP3 * (q11EdgeS004G036082E2AtanDown ^ 2)) = N3.frac (2202822200140209694025471016441858766230728127578908510086089133091009453241180161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2202822200140209694025471016441858766230728127578908510086089133091009453241180161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2202822200140209694025471016441858766230728127578908510086089133091009453241180161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082E2AtanP3 * (q11EdgeS004G036082E2AtanDown ^ 2)) = q11EdgeS004G036082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E2AtanDown ^ 2) 3 q11EdgeS004G036082E2AtanP3 q11EdgeS004G036082E2AtanP4 q11EdgeS004G036082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9f2af45335b7f108 : q11EdgeS004G036082E2AtanP5 = N3.frac (477226229846921122016478568552839173789989364259224252475488401310319832499424719892930088158607362049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanP5_exact : (q11EdgeS004G036082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G036082E2AtanP5 = N3.frac (477226229846921122016478568552839173789989364259224252475488401310319832499424719892930088158607362049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9f2af45335b7f108
  have hBridge2 : q11EdgeS004G036082E2AtanP4 = N3.frac (2202822200140209694025471016441858766230728127578908510086089133091009453241180161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a50274e4be299f70
  have hBridge3 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14718800897 : Int) * (14718800897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E2AtanDown ^ 2) = (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) := pow_two q11EdgeS004G036082E2AtanDown
  have hBridge10 : (q11EdgeS004G036082E2AtanDown ^ 2) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2202822200140209694025471016441858766230728127578908510086089133091009453241180161 : Int) * (216643099845528004609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (477226229846921122016478568552839173789989364259224252475488401310319832499424719892930088158607362049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E2AtanP4 * (q11EdgeS004G036082E2AtanDown ^ 2)) = N3.frac (477226229846921122016478568552839173789989364259224252475488401310319832499424719892930088158607362049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (477226229846921122016478568552839173789989364259224252475488401310319832499424719892930088158607362049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (477226229846921122016478568552839173789989364259224252475488401310319832499424719892930088158607362049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082E2AtanP4 * (q11EdgeS004G036082E2AtanDown ^ 2)) = q11EdgeS004G036082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E2AtanDown ^ 2) 4 q11EdgeS004G036082E2AtanP4 q11EdgeS004G036082E2AtanP5 q11EdgeS004G036082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_07bdb597d614e14e : q11EdgeS004G036082E2AtanP6 = N3.frac (103387769761631429351750261979179566343757594446496060573682572416282685836474436007649015040501828005596091792588203683841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanP6_exact : (q11EdgeS004G036082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G036082E2AtanP6 = N3.frac (103387769761631429351750261979179566343757594446496060573682572416282685836474436007649015040501828005596091792588203683841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_07bdb597d614e14e
  have hBridge2 : q11EdgeS004G036082E2AtanP5 = N3.frac (477226229846921122016478568552839173789989364259224252475488401310319832499424719892930088158607362049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9f2af45335b7f108
  have hBridge3 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14718800897 : Int) * (14718800897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216643099845528004609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E2AtanDown ^ 2) = (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanDown) := pow_two q11EdgeS004G036082E2AtanDown
  have hBridge10 : (q11EdgeS004G036082E2AtanDown ^ 2) = N3.frac (216643099845528004609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (477226229846921122016478568552839173789989364259224252475488401310319832499424719892930088158607362049 : Int) * (216643099845528004609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (103387769761631429351750261979179566343757594446496060573682572416282685836474436007649015040501828005596091792588203683841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E2AtanP5 * (q11EdgeS004G036082E2AtanDown ^ 2)) = N3.frac (103387769761631429351750261979179566343757594446496060573682572416282685836474436007649015040501828005596091792588203683841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103387769761631429351750261979179566343757594446496060573682572416282685836474436007649015040501828005596091792588203683841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (103387769761631429351750261979179566343757594446496060573682572416282685836474436007649015040501828005596091792588203683841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082E2AtanP5 * (q11EdgeS004G036082E2AtanDown ^ 2)) = q11EdgeS004G036082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E2AtanDown ^ 2) 5 q11EdgeS004G036082E2AtanP5 q11EdgeS004G036082E2AtanP6 q11EdgeS004G036082E2AtanP5_exact hBridge19
def q11EdgeS004G036082E2AtanSeries : QI := ⟨((505188267165181576732241293194324241550023905177664609461726075335222885400459265542433055317060530496657983218079272746661445570152647809294140044495670903 : Rat) / (45045 * 2 ^ 507)), ((505188267182347001968493017928586138749784551831803713076466856426248434850840457590434975800957141830424413475637835181994803844069091309658849992725115273 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G036082E2AtanShifted : QI := ⟨((489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G036082E2AtanPositive : QI := ⟨((489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G036082E2AtanValue : QI := ⟨((-298787459743 : Rat) / 1099511627776), ((-298787459741 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3f3463c783a25188 : q11EdgeS004G036082E2AtanSeries.lo = N3.frac (505188267165181576732241293194324241550023905177664609461726075335222885400459265542433055317060530496657983218079272746661445570152647809294140044495670903) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9638feb212f232d8 : q11EdgeS004G036082E2AtanSeries.hi = N3.frac (505188267182347001968493017928586138749784551831803713076466856426248434850840457590434975800957141830424413475637835181994803844069091309658849992725115273) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanSeries_exact : atser q11EdgeS004G036082E2AtanRatio = q11EdgeS004G036082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082E2AtanRatio q11EdgeS004G036082E2AtanDown q11EdgeS004G036082E2AtanUp q11EdgeS004G036082E2AtanH0 q11EdgeS004G036082E2AtanP6 q11EdgeS004G036082E2AtanSeries
    q11EdgeS004G036082E2AtanDown_exact q11EdgeS004G036082E2AtanUp_exact q11EdgeS004G036082E2AtanH0_exact q11EdgeS004G036082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082E2AtanDown = N3.frac (14718800897) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G036082E2AtanUp = N3.frac (29437601795) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G036082E2AtanH0 = N3.frac (8735702007930040615382261321786169022163307004015069012721814902984739982110453138797139248586860001485245478370026186437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68e1c9afbc78be11
  have hBridge7 : q11EdgeS004G036082E2AtanP6 = N3.frac (103387769761631429351750261979179566343757594446496060573682572416282685836474436007649015040501828005596091792588203683841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_07bdb597d614e14e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (14718800897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14718800897 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G036082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14718800897 : Int) * (8735702007930040615382261321786169022163307004015069012721814902984739982110453138797139248586860001485245478370026186437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (128579058550245382922934859940994670245610896011183380385966753605519758825999101612403798673134180972274452479297935530842404833989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanH0) = N3.frac (128579058550245382922934859940994670245610896011183380385966753605519758825999101612403798673134180972274452479297935530842404833989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14718800897 : Int) * (103387769761631429351750261979179566343757594446496060573682572416282685836474436007649015040501828005596091792588203683841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1521743998306330158525933884539133196424570291489648434878885381474049053695469124026953421439304797378907476896441590333337615205377 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanP6) = N3.frac (1521743998306330158525933884539133196424570291489648434878885381474049053695469124026953421439304797378907476896441590333337615205377) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1521743998306330158525933884539133196424570291489648434878885381474049053695469124026953421439304797378907476896441590333337615205377 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1521743998306330158525933884539133196424570291489648434878885381474049053695469124026953421439304797378907476896441590333337615205377 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanP6) / (13 : Rat)) = N3.frac (1521743998306330158525933884539133196424570291489648434878885381474049053695469124026953421439304797378907476896441590333337615205377) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((128579058550245382922934859940994670245610896011183380385966753605519758825999101612403798673134180972274452479297935530842404833989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1521743998306330158525933884539133196424570291489648434878885381474049053695469124026953421439304797378907476896441590333337615205377 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (505188267165181576732241293194324241550023905177664609461726075335222885400459265542433055317060530496657983218079272746661445570152647809294140044495670903 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanH0) - ((q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanP6) / (13 : Rat))) = N3.frac (505188267165181576732241293194324241550023905177664609461726075335222885400459265542433055317060530496657983218079272746661445570152647809294140044495670903) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((128579058550245382922934859940994670245610896011183380385966753605519758825999101612403798673134180972274452479297935530842404833989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1521743998306330158525933884539133196424570291489648434878885381474049053695469124026953421439304797378907476896441590333337615205377 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (505188267165181576742786979102587109548608626997520802512948347455246149054169941236048215259170131526164770428653654992497274385044988030304169717868933513 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanH0) + ((q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanP6) / (13 : Rat))) = N3.frac (505188267165181576742786979102587109548608626997520802512948347455246149054169941236048215259170131526164770428653654992497274385044988030304169717868933513) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29437601795 : Int) * 549755813888 - (14718800897 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G036082E2AtanUp - q11EdgeS004G036082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((505188267165181576742786979102587109548608626997520802512948347455246149054169941236048215259170131526164770428653654992497274385044988030304169717868933513 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (505188267182347001968493017928586138749784551831803713076466856426248434850840457590434975800957141830424413475637835181994803844069091309658849992725115273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanH0) + ((q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G036082E2AtanUp - q11EdgeS004G036082E2AtanDown)) = N3.frac (505188267182347001968493017928586138749784551831803713076466856426248434850840457590434975800957141830424413475637835181994803844069091309658849992725115273) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G036082E2AtanSeries.lo = N3.frac (505188267165181576732241293194324241550023905177664609461726075335222885400459265542433055317060530496657983218079272746661445570152647809294140044495670903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f3463c783a25188
  have hBridge52 : q11EdgeS004G036082E2AtanSeries.hi = N3.frac (505188267182347001968493017928586138749784551831803713076466856426248434850840457590434975800957141830424413475637835181994803844069091309658849992725115273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9638feb212f232d8
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (505188267165181576732241293194324241550023905177664609461726075335222885400459265542433055317060530496657983218079272746661445570152647809294140044495670903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (505188267165181576732241293194324241550023905177664609461726075335222885400459265542433055317060530496657983218079272746661445570152647809294140044495670903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanH0) - ((q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanP6) / (13 : Rat))) = q11EdgeS004G036082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (505188267182347001968493017928586138749784551831803713076466856426248434850840457590434975800957141830424413475637835181994803844069091309658849992725115273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (505188267182347001968493017928586138749784551831803713076466856426248434850840457590434975800957141830424413475637835181994803844069091309658849992725115273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanH0) + ((q11EdgeS004G036082E2AtanDown * q11EdgeS004G036082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G036082E2AtanUp - q11EdgeS004G036082E2AtanDown)) = q11EdgeS004G036082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b671ee535f542ac6 : q11EdgeS004G036082E2AtanShifted.lo = N3.frac (489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06413b3c61da9757 : q11EdgeS004G036082E2AtanShifted.hi = N3.frac (489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanShifted_exact : atanS q11EdgeS004G036082E2AtanReduced = q11EdgeS004G036082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082E2AtanReduced q11EdgeS004G036082E2AtanRatio q11EdgeS004G036082E2AtanIndex q11EdgeS004G036082E2AtanSeries q11EdgeS004G036082E2AtanShifted
    q11EdgeS004G036082E2AtanIndex_exact q11EdgeS004G036082E2AtanRatio_exact q11EdgeS004G036082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082E2AtanSeries.lo = N3.frac (505188267165181576732241293194324241550023905177664609461726075335222885400459265542433055317060530496657983218079272746661445570152647809294140044495670903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f3463c783a25188
  have hBridge9 : q11EdgeS004G036082E2AtanSeries.hi = N3.frac (505188267182347001968493017928586138749784551831803713076466856426248434850840457590434975800957141830424413475637835181994803844069091309658849992725115273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9638feb212f232d8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (505188267165181576732241293194324241550023905177664609461726075335222885400459265542433055317060530496657983218079272746661445570152647809294140044495670903 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G036082E2AtanSeries.lo) = N3.frac (489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (505188267182347001968493017928586138749784551831803713076466856426248434850840457590434975800957141830424413475637835181994803844069091309658849992725115273 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G036082E2AtanSeries.hi) = N3.frac (489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082E2AtanShifted.lo = N3.frac (489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b671ee535f542ac6
  have hBridge21 : q11EdgeS004G036082E2AtanShifted.hi = N3.frac (489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_06413b3c61da9757
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G036082E2AtanSeries.lo) = q11EdgeS004G036082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G036082E2AtanSeries.hi) = q11EdgeS004G036082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bb46782e9b65552e : q11EdgeS004G036082E2AtanPositive.lo = N3.frac (489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eef8445f25a16d69 : q11EdgeS004G036082E2AtanPositive.hi = N3.frac (489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G036082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E2AtanPositive_exact : atanP q11EdgeS004G036082E2AtanMagnitude = q11EdgeS004G036082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082E2AtanMagnitude q11EdgeS004G036082E2AtanReduced q11EdgeS004G036082E2AtanShifted q11EdgeS004G036082E2AtanPositive
    q11EdgeS004G036082E2AtanReduced_exact q11EdgeS004G036082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082E2AtanMagnitude = N3.frac (462285316183129) (1659087109375000) := rfl
  have hInt5 : 0 < (1659087109375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1659087109374999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (462285316183129 : Int) * 1 ≤ (1 : Int) * 1659087109375000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1196801793191871 rfl
  have hBridge8 : q11EdgeS004G036082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082E2AtanShifted.lo = N3.frac (489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b671ee535f542ac6
  have hBridge10 : q11EdgeS004G036082E2AtanShifted.hi = N3.frac (489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_06413b3c61da9757
  have hBridge11 : q11EdgeS004G036082E2AtanPositive.lo = N3.frac (489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb46782e9b65552e
  have hBridge12 : q11EdgeS004G036082E2AtanPositive.hi = N3.frac (489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eef8445f25a16d69
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G036082E2AtanShifted.lo = q11EdgeS004G036082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G036082E2AtanShifted.hi = q11EdgeS004G036082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G036082E2AtanValue_exact : atanI q11EdgeS004G036082E2AtanArgument = q11EdgeS004G036082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082E2AtanArgument q11EdgeS004G036082E2AtanMagnitude q11EdgeS004G036082E2AtanPositive q11EdgeS004G036082E2AtanValue
    q11EdgeS004G036082E2AtanMagnitude_exact q11EdgeS004G036082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082E2AtanArgument = N3.frac (-462285316183129) (1659087109375000) := rfl
  have hInt5 : 0 < (1659087109375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1659087109374999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-462285316183129 : Int) * 1 < (0 : Int) * 1659087109375000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462285316183128 rfl
  have hBridge8 : q11EdgeS004G036082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082E2AtanPositive.lo = N3.frac (489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb46782e9b65552e
  have hBridge10 : q11EdgeS004G036082E2AtanPositive.hi = N3.frac (489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eef8445f25a16d69
  have hBridge11 : (-q11EdgeS004G036082E2AtanPositive.hi) = N3.frac (-489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-298787459743 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 710178949452402223967385599545100702449549569345294551860184681723767804217119938627684193020973294880791081983803348112724456217466950969220913637463823251024591481470976 rfl
  have hInt14 : (-489121799334559151671765197235707564637154325870171264162492164918190903474298421568447929966932777553103231629057545019070584970989464824077891560566487815191889400693049 : Int) * 1099511627776 < ((-298787459743 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1089746342694591312833690204820123953453754153359903854417584601429190531464625243558801418658962651882657290654452796889841355807794371419538650879912176748975408518529023 rfl
  have hBridge15 : (rdn (-q11EdgeS004G036082E2AtanPositive.hi)) = N3.frac (-298787459743) 1099511627776 := root129_rdn_cert (-298787459743 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G036082E2AtanPositive.lo) = N3.frac (-489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-298787459741 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 710178954516275114349116534018902464278455693473481000528162512346122515271304680284122829841201132866334247255347949690033977379659885800849758714678506187002546673942527 rfl
  have hInt19 : (-489121799332922129150364851052214101588538379681540158759497052196002709968858324129155990300202560186227205762299525310284388158391514364558608368272037751705569002127047 : Int) * 1099511627776 ≤ (-298787459741 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1089746337630718422451959270346322191624848029231717405749606770806835820410440501902362781838734813897114125382908195312531834645601436587909805802697493812997453326057472 rfl
  have hBridge20 : (rup (-q11EdgeS004G036082E2AtanPositive.lo)) = N3.frac (-298787459741) 1099511627776 := root129_rup_cert (-298787459741 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G036082E2AtanValue.lo = N3.frac (-298787459743) (1099511627776) := rfl
  have hBridge22 : q11EdgeS004G036082E2AtanValue.hi = N3.frac (-298787459741) (1099511627776) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-298787459743 : Int) * 1099511627776 = (-298787459743 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G036082E2AtanPositive.hi)) = q11EdgeS004G036082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-298787459741 : Int) * 1099511627776 = (-298787459741 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G036082E2AtanPositive.lo)) = q11EdgeS004G036082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G036082E2 : EV := ⟨⟨((-8987617971 : Rat) / 1099511627776), ((-561726123 : Rat) / 68719476736)⟩, ⟨((117871188979 : Rat) / 2199023255552), ((117871188981 : Rat) / 2199023255552)⟩, ⟨((-298787459743 : Rat) / 1099511627776), ((-298787459741 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G036082E2AtU_exact : edge q11EdgeS004G036082E2U q11EdgeS004G036082Y = q11EdgeS004G036082E2 := by
  refine q11Edge082_exact q11EdgeS004G036082E2U q11EdgeS004G036082Y q11EdgeS004G036082E2LogArgument q11EdgeS004G036082E2AtanArgument q11EdgeS004G036082E2LogValue q11EdgeS004G036082E2AtanValue q11EdgeS004G036082E2
    q11EdgeS004G036082E2LogArgument_exact q11EdgeS004G036082E2AtanArgument_exact q11EdgeS004G036082E2LogValue_exact q11EdgeS004G036082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082E2U = N3.frac (-924570632366258) (3264803286055625) := rfl
  have hBridge5 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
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
  have hInt16 : 0 < (3264803286055625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3264803286055624 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-924570632366258 : Int) * 1 < (0 : Int) * 3264803286055625 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924570632366257 rfl
  have hBridge19 : q11EdgeS004G036082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082E2LogValue.lo = N3.frac (117871188979) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G036082E2LogValue.hi = N3.frac (117871188981) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (117871188979 : Int) * (2199023255552 : Int) = (117871188979 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.lo) = N3.frac (117871188979) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (117871188981 : Int) * (2199023255552 : Int) = (117871188981 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.hi) = N3.frac (117871188981) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082E2AtanValue.lo = N3.frac (-298787459743) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G036082E2AtanValue.hi = N3.frac (-298787459741) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((117871188981 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2081152066571 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2081152066571) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-924570632366258 : Int) * (-2081152066571 : Int) * (3589689175419454006231040000 : Int) = (962086041119947068235080659 : Int) * 3264803286055625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.hi) - (1 : Rat))) = N3.frac (962086041119947068235080659) (3589689175419454006231040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (-298787459743 : Int) * (358968917541945400623104 : Int) = (-99142884580502610078125 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082E2AtanValue.lo) = N3.frac (-99142884580502610078125) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((962086041119947068235080659 : Int) * 358968917541945400623104 + (-99142884580502610078125 : Int) * 3589689175419454006231040000) * (3589689175419454006231040000 : Int) = (-29342804685079032546169341 : Int) * 3589689175419454006231040000 * 358968917541945400623104 := rfl
  have hBridge57 : ((q11EdgeS004G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082E2AtanValue.lo)) = N3.frac (-29342804685079032546169341) (3589689175419454006231040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((117871188979 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2081152066573 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2081152066573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-924570632366258 : Int) * (-2081152066573 : Int) * (3589689175419454006231040000 : Int) = (962086041120871638867446917 : Int) * 3264803286055625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.lo) - (1 : Rat))) = N3.frac (962086041120871638867446917) (3589689175419454006231040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (-298787459741 : Int) * (358968917541945400623104 : Int) = (-99142884579838975234375 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082E2AtanValue.hi) = N3.frac (-99142884579838975234375) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((962086041120871638867446917 : Int) * 358968917541945400623104 + (-99142884579838975234375 : Int) * 3589689175419454006231040000) * (3589689175419454006231040000 : Int) = (-29342804677518113476303083 : Int) * 3589689175419454006231040000 * 358968917541945400623104 := rfl
  have hBridge77 : ((q11EdgeS004G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082E2AtanValue.hi)) = N3.frac (-29342804677518113476303083) (3589689175419454006231040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3589689175419454006231040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-8987617971 : Int) * 3589689175419454006231040000 ≤ (-29342804685079032546169341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499570155364107085764624384 rfl
  have hInt80 : (-29342804685079032546169341 : Int) * 1099511627776 < ((-8987617971 : Int)+1) * 3589689175419454006231040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3090119020055346920466415615 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082E2AtanValue.lo))) = N3.frac (-8987617971) 1099511627776 := root129_rdn_cert (-8987617971 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3589689175419454006231040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-8987617968 : Int)-1) * 3589689175419454006231040000 < (-29342804677518113476303083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1633510238516448277500526591 rfl
  have hInt84 : (-29342804677518113476303083 : Int) * 1099511627776 ≤ (-8987617968 : Int) * 3589689175419454006231040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1956178936903005728730513408 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082E2AtanValue.hi))) = N3.frac (-8987617968) 1099511627776 := root129_rup_cert (-8987617968 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082E2.g.lo = N3.frac (-8987617971) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-8987617971 : Int) * 1099511627776 = (-8987617971 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082E2AtanValue.lo))) = q11EdgeS004G036082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082E2.g.hi = N3.frac (-561726123) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-8987617968 : Int) * 68719476736 = (-561726123 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082E2AtanValue.hi))) = q11EdgeS004G036082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082E2.l.lo = N3.frac (117871188979) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (117871188979 : Int) * 2199023255552 = (117871188979 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.lo) = q11EdgeS004G036082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082E2.l.hi = N3.frac (117871188981) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (117871188981 : Int) * 2199023255552 = (117871188981 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E2LogValue.hi) = q11EdgeS004G036082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082E2.a.lo = N3.frac (-298787459743) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-298787459743 : Int) * 1099511627776 = (-298787459743 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G036082E2AtanValue.lo = q11EdgeS004G036082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082E2.a.hi = N3.frac (-298787459741) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-298787459741 : Int) * 1099511627776 = (-298787459741 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G036082E2AtanValue.hi = q11EdgeS004G036082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082E2_exact : edge (q11EdgeS004G036082X - 2) q11EdgeS004G036082Y = q11EdgeS004G036082E2 := by
  rw [q11EdgeS004G036082E2U_exact]
  exact q11EdgeS004G036082E2AtU_exact

end Li2Lean.P0.Q11Data
end
