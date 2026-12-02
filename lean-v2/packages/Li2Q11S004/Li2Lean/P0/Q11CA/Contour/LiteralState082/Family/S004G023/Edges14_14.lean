/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G023.Coordinates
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
def q11EdgeS004G023082E0U : Rat := ((744085779782452344001 : Rat) / 365191213166096245000)
def q11EdgeS004G023082E0LogArgument : Rat := ((640013019850811827446358044190659240688001 : Rat) / 133364622173725147400178332603100025000000)
def q11EdgeS004G023082E0AtanArgument : Rat := ((15831612335796858383 : Rat) / 6252183762500000000)
theorem q11EdgeS004G023082E0U_exact : q11EdgeS004G023082X = q11EdgeS004G023082E0U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : q11EdgeS004G023082E0U = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (744085779782452344001 : Int) * 365191213166096245000 = (744085779782452344001 : Int) * 365191213166096245000 := rfl
  have hBridge6 : q11EdgeS004G023082X = q11EdgeS004G023082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G023082E0LogArgument_exact : q11EdgeS004G023082E0U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082E0LogArgument := by
  have hBridge1 : q11EdgeS004G023082E0U = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hInt2 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (744085779782452344001 : Int) * (744085779782452344001 : Int) * (133364622173725147400178332603100025000000 : Int) = (553663647674460165444951794190659240688001 : Int) * 365191213166096245000 * 365191213166096245000 := rfl
  have hBridge6 : (q11EdgeS004G023082E0U * q11EdgeS004G023082E0U) = N3.frac (553663647674460165444951794190659240688001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0U ^ 2) = (q11EdgeS004G023082E0U * q11EdgeS004G023082E0U) := pow_two q11EdgeS004G023082E0U
  have hBridge8 : (q11EdgeS004G023082E0U ^ 2) = N3.frac (553663647674460165444951794190659240688001) (133364622173725147400178332603100025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt10 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58770527367500000 : Int) * (58770527367500000 : Int) * (5334584886949005896007133304124001 : Int) = (3453974887054066480056250000000000 : Int) * 73038242633219249 * 73038242633219249 := rfl
  have hBridge14 : (q11EdgeS004G023082Y * q11EdgeS004G023082Y) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G023082Y ^ 2) = (q11EdgeS004G023082Y * q11EdgeS004G023082Y) := pow_two q11EdgeS004G023082Y
  have hBridge16 : (q11EdgeS004G023082Y ^ 2) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := hBridge15.trans hBridge14
  have hInt17 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((553663647674460165444951794190659240688001 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 133364622173725147400178332603100025000000) * (133364622173725147400178332603100025000000 : Int) = (640013019850811827446358044190659240688001 : Int) * 133364622173725147400178332603100025000000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082E0U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (640013019850811827446358044190659240688001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082E0LogArgument = N3.frac (640013019850811827446358044190659240688001) (133364622173725147400178332603100025000000) := rfl
  have hInt23 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (640013019850811827446358044190659240688001 : Int) * 133364622173725147400178332603100025000000 = (640013019850811827446358044190659240688001 : Int) * 133364622173725147400178332603100025000000 := rfl
  have hBridge26 : ((q11EdgeS004G023082E0U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082E0AtanArgument_exact : q11EdgeS004G023082E0U / q11EdgeS004G023082Y = q11EdgeS004G023082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G023082E0U = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6252183762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (744085779782452344001 : Int) * 73038242633219249 * (6252183762500000000 : Int) = (15831612335796858383 : Int) * 365191213166096245000 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082E0U / q11EdgeS004G023082Y) = N3.frac (15831612335796858383) (6252183762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082E0AtanArgument = N3.frac (15831612335796858383) (6252183762500000000) := rfl
  have hInt10 : (6252183762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6252183762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15831612335796858383 : Int) * 6252183762500000000 = (15831612335796858383 : Int) * 6252183762500000000 := rfl
  have hBridge13 : (q11EdgeS004G023082E0U / q11EdgeS004G023082Y) = q11EdgeS004G023082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082E0LogK : Int := 2
def q11EdgeS004G023082E0LogDown : Rat := ((41222851225 : Rat) / 34359738368)
def q11EdgeS004G023082E0LogUp : Rat := ((1319131239201 : Rat) / 1099511627776)
def q11EdgeS004G023082E0LogY : Rat := ((6863112857 : Rat) / 75582589593)
theorem q11EdgeS004G023082E0LogK_exact : logRed q11EdgeS004G023082E0LogArgument = q11EdgeS004G023082E0LogK := by
  have hBridge1 : q11EdgeS004G023082E0LogArgument = N3.frac (640013019850811827446358044190659240688001) (133364622173725147400178332603100025000000) := rfl
  have hInt2 : (133364622173725147400178332603100025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11910534381312722696051190108657521687999 : Int) * 640013019850811827446358044190659240688001 + (57158314950205007657628383938518319061585 : Int) * 133364622173725147400178332603100025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082E0LogArgument.num = (640013019850811827446358044190659240688001 : Int) ∧ q11EdgeS004G023082E0LogArgument.den = (133364622173725147400178332603100025000000 : Nat) := N3.canonical hInt2 (-11910534381312722696051190108657521687999) (57158314950205007657628383938518319061585) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 640013019850811827446358044190659240688001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (640013019850811827446358044190659240688001 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 640013019850811827446358044190659240688001 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 133364622173725147400178332603100025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (133364622173725147400178332603100025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 133364622173725147400178332603100025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (533458488694900589600713330412400100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (640013019850811827446358044190659240688001 : Int) * 1 * (533458488694900589600713330412400100000000 : Int) = (640013019850811827446358044190659240688001 : Int) * 133364622173725147400178332603100025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082E0LogArgument / pow2z (2 : Int)) = N3.frac (640013019850811827446358044190659240688001) (533458488694900589600713330412400100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (533458488694900589600713330412400100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533458488694900589600713330412400099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (640013019850811827446358044190659240688001 : Int) * 3 ≤ (4 : Int) * 533458488694900589600713330412400100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213794895227166876063779189077622677935997 rfl
  have hBridge42 : (q11EdgeS004G023082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (533458488694900589600713330412400100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533458488694900589600713330412400099999999 rfl
  have hInt45 : (2 : Int) * 533458488694900589600713330412400100000000 ≤ (640013019850811827446358044190659240688001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 853122082162634303137647471747177522064003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G023082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 640013019850811827446358044190659240688001 : Int) - (Nat.log2 133364622173725147400178332603100025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G023082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G023082E0LogDown_exact : rdn (q11EdgeS004G023082E0LogArgument / pow2z q11EdgeS004G023082E0LogK) = q11EdgeS004G023082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G023082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G023082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E0LogArgument = N3.frac (640013019850811827446358044190659240688001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (533458488694900589600713330412400100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (640013019850811827446358044190659240688001 : Int) * 1 * (533458488694900589600713330412400100000000 : Int) = (640013019850811827446358044190659240688001 : Int) * 133364622173725147400178332603100025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E0LogArgument / pow2z q11EdgeS004G023082E0LogK) = N3.frac (640013019850811827446358044190659240688001) (533458488694900589600713330412400100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (533458488694900589600713330412400100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1319131239200 : Int) * 533458488694900589600713330412400100000000 ≤ (640013019850811827446358044190659240688001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136107589818757740115091264196229661515776 rfl
  have hInt18 : (640013019850811827446358044190659240688001 : Int) * 1099511627776 < ((1319131239200 : Int)+1) * 533458488694900589600713330412400100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397350898876142849485622066216170438484223 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082E0LogArgument / pow2z q11EdgeS004G023082E0LogK)) = N3.frac (1319131239200) 1099511627776 := root129_rdn_cert (1319131239200 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082E0LogDown = N3.frac (41222851225) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1319131239200 : Int) * 34359738368 = (41222851225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082E0LogArgument / pow2z q11EdgeS004G023082E0LogK)) = q11EdgeS004G023082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082E0LogUp_exact : rup (q11EdgeS004G023082E0LogArgument / pow2z q11EdgeS004G023082E0LogK) = q11EdgeS004G023082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G023082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G023082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E0LogArgument = N3.frac (640013019850811827446358044190659240688001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (533458488694900589600713330412400100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (640013019850811827446358044190659240688001 : Int) * 1 * (533458488694900589600713330412400100000000 : Int) = (640013019850811827446358044190659240688001 : Int) * 133364622173725147400178332603100025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E0LogArgument / pow2z q11EdgeS004G023082E0LogK) = N3.frac (640013019850811827446358044190659240688001) (533458488694900589600713330412400100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (533458488694900589600713330412400100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1319131239201 : Int)-1) * 533458488694900589600713330412400100000000 < (640013019850811827446358044190659240688001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136107589818757740115091264196229661515775 rfl
  have hInt18 : (640013019850811827446358044190659240688001 : Int) * 1099511627776 ≤ (1319131239201 : Int) * 533458488694900589600713330412400100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 397350898876142849485622066216170438484224 rfl
  have hBridge19 : (rup (q11EdgeS004G023082E0LogArgument / pow2z q11EdgeS004G023082E0LogK)) = N3.frac (1319131239201) 1099511627776 := root129_rup_cert (1319131239201 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082E0LogUp = N3.frac (1319131239201) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1319131239201 : Int) * 1099511627776 = (1319131239201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082E0LogArgument / pow2z q11EdgeS004G023082E0LogK)) = q11EdgeS004G023082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082E0LogY_exact : logCoordinate q11EdgeS004G023082E0LogDown = q11EdgeS004G023082E0LogY := by
  have hBridge1 : q11EdgeS004G023082E0LogDown = N3.frac (41222851225) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((41222851225 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (6863112857 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082E0LogDown - (1 : Rat)) = N3.frac (6863112857) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((41222851225 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (75582589593 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082E0LogDown + (1 : Rat)) = N3.frac (75582589593) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6863112857 : Int) * 34359738368 * (75582589593 : Int) = (6863112857 : Int) * 34359738368 * (75582589593 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082E0LogDown - (1 : Rat)) / (q11EdgeS004G023082E0LogDown + (1 : Rat))) = N3.frac (6863112857) (75582589593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082E0LogDown = ((q11EdgeS004G023082E0LogDown - (1 : Rat)) / (q11EdgeS004G023082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082E0LogDown = N3.frac (6863112857) (75582589593) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt23 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6863112857 : Int) * 75582589593 = (6863112857 : Int) * 75582589593 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082E0LogDown = q11EdgeS004G023082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082E0LogH0 : Rat := ((111855412731760891074799779021968568766582637513149156781267056752496208600449148502634003377333013060792992028 : Rat) / 111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565)
def q11EdgeS004G023082E0LogH1 : Rat := ((6541090988315792482403648952679226457296078962858962222634377766426339255525621291150687 : Rat) / 19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685)
def q11EdgeS004G023082E0LogH2 : Rat := ((687651953942263055581576810886956490122719950772025749542690115808 : Rat) / 3417999855036784454303571116208906993623485261374121423008238031565)
def q11EdgeS004G023082E0LogH3 : Rat := ((17205025567289266330684088519721892719173051 : Rat) / 119662618105840954439681436747430047446407737)
def q11EdgeS004G023082E0LogH4 : Rat := ((2343108415119031825340 : Rat) / 20946668781807530320713)
def q11EdgeS004G023082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082E0LogP1 : Rat := ((47102318087918702449 : Rat) / 5712727849583871905649)
def q11EdgeS004G023082E0LogP2 : Rat := ((2218628369255473369530051804315798597601 : Rat) / 32635259483411169392640391840208194758111201)
def q11EdgeS004G023082E0LogP3 : Rat := ((104502539167551657333618073483712565515352610050293804224849 : Rat) / 186436355729279152052922060884122199652190105165861168527722074449)
def q11EdgeS004G023082E0LogP4 : Rat := ((4922311840865201091392052904728373208723114416105639224355888998654758322955201 : Rat) / 1065060161549578666929742456693424886059489358100763743215613302923304661494581081662401)
def q11EdgeS004G023082E0LogP5 : Rat := ((231852298056361367038912592063987493034036498483343007917058497104426557294582835529822563075987249 : Rat) / 6084398846366575750940619351803510585968069570333361529931447629338462285099716303000787337542618760742803249)
def q11EdgeS004G023082E0LogP6 : Rat := ((10920780692465668238115675345915247631105007143685855201548680651079296187585866968023279606109384755187439121749072801 : Rat) / 34758514737614319304323193879676655925603942530050180045320976365688003422600418441764406587928624218803677863478780724755898653601)
theorem q11EdgeS004G023082E0LogH6_exact : hsum (q11EdgeS004G023082E0LogY ^ 2) 6 0 = q11EdgeS004G023082E0LogH6 := by
  have hBridge1 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt2 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge6 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge8 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082E0LogH5_exact : hsum (q11EdgeS004G023082E0LogY ^ 2) 5 1 = q11EdgeS004G023082E0LogH5 := by
  have hBridge1 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt2 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge6 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge8 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (47102318087918702449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5712727849583871905649 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH6)) = q11EdgeS004G023082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082E0LogY ^ 2) 5 0 q11EdgeS004G023082E0LogH6 q11EdgeS004G023082E0LogH5 q11EdgeS004G023082E0LogH6_exact hBridge32
theorem q11EdgeS004G023082E0LogH4_exact : hsum (q11EdgeS004G023082E0LogY ^ 2) 4 2 = q11EdgeS004G023082E0LogH4 := by
  have hBridge1 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt2 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge6 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge8 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E0LogH4 = N3.frac (2343108415119031825340) (20946668781807530320713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62840006345422590962139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (47102318087918702449 : Int) * (1 : Int) * (62840006345422590962139 : Int) = (47102318087918702449 : Int) * 5712727849583871905649 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH5) = N3.frac (47102318087918702449) (62840006345422590962139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62840006345422590962139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20946668781807530320713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62840006345422590962139 + (47102318087918702449 : Int) * 9) * (20946668781807530320713 : Int) = (2343108415119031825340 : Int) * 9 * 62840006345422590962139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH5)) = N3.frac (2343108415119031825340) (20946668781807530320713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20946668781807530320713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20946668781807530320713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2343108415119031825340 : Int) * 20946668781807530320713 = (2343108415119031825340 : Int) * 20946668781807530320713 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH5)) = q11EdgeS004G023082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082E0LogY ^ 2) 4 1 q11EdgeS004G023082E0LogH5 q11EdgeS004G023082E0LogH4 q11EdgeS004G023082E0LogH5_exact hBridge32
theorem q11EdgeS004G023082E0LogH3_exact : hsum (q11EdgeS004G023082E0LogY ^ 2) 3 3 = q11EdgeS004G023082E0LogH3 := by
  have hBridge1 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt2 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge6 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge8 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E0LogH3 = N3.frac (17205025567289266330684088519721892719173051) (119662618105840954439681436747430047446407737) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082E0LogH4 = N3.frac (2343108415119031825340) (20946668781807530320713) := rfl
  have hInt19 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20946668781807530320713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119662618105840954439681436747430047446407737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (47102318087918702449 : Int) * (2343108415119031825340 : Int) * (119662618105840954439681436747430047446407737 : Int) = (110365837883415696443883270089028798257660 : Int) * 5712727849583871905649 * 20946668781807530320713 := rfl
  have hBridge23 : ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH4) = N3.frac (110365837883415696443883270089028798257660) (119662618105840954439681436747430047446407737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119662618105840954439681436747430047446407737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119662618105840954439681436747430047446407737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119662618105840954439681436747430047446407737 + (110365837883415696443883270089028798257660 : Int) * 7) * (119662618105840954439681436747430047446407737 : Int) = (17205025567289266330684088519721892719173051 : Int) * 7 * 119662618105840954439681436747430047446407737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH4)) = N3.frac (17205025567289266330684088519721892719173051) (119662618105840954439681436747430047446407737) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119662618105840954439681436747430047446407737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119662618105840954439681436747430047446407737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17205025567289266330684088519721892719173051 : Int) * 119662618105840954439681436747430047446407737 = (17205025567289266330684088519721892719173051 : Int) * 119662618105840954439681436747430047446407737 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH4)) = q11EdgeS004G023082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082E0LogY ^ 2) 3 2 q11EdgeS004G023082E0LogH4 q11EdgeS004G023082E0LogH3 q11EdgeS004G023082E0LogH4_exact hBridge32
theorem q11EdgeS004G023082E0LogH2_exact : hsum (q11EdgeS004G023082E0LogY ^ 2) 2 4 = q11EdgeS004G023082E0LogH2 := by
  have hBridge1 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt2 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge6 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge8 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E0LogH2 = N3.frac (687651953942263055581576810886956490122719950772025749542690115808) (3417999855036784454303571116208906993623485261374121423008238031565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082E0LogH3 = N3.frac (17205025567289266330684088519721892719173051) (119662618105840954439681436747430047446407737) := rfl
  have hInt19 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119662618105840954439681436747430047446407737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (683599971007356890860714223241781398724697052274824284601647606313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (47102318087918702449 : Int) * (17205025567289266330684088519721892719173051 : Int) * (683599971007356890860714223241781398724697052274824284601647606313 : Int) = (810396586981232944172517529035018279604579699440292988208501899 : Int) * 5712727849583871905649 * 119662618105840954439681436747430047446407737 := rfl
  have hBridge23 : ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH3) = N3.frac (810396586981232944172517529035018279604579699440292988208501899) (683599971007356890860714223241781398724697052274824284601647606313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (683599971007356890860714223241781398724697052274824284601647606313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3417999855036784454303571116208906993623485261374121423008238031565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 683599971007356890860714223241781398724697052274824284601647606313 + (810396586981232944172517529035018279604579699440292988208501899 : Int) * 5) * (3417999855036784454303571116208906993623485261374121423008238031565 : Int) = (687651953942263055581576810886956490122719950772025749542690115808 : Int) * 5 * 683599971007356890860714223241781398724697052274824284601647606313 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH3)) = N3.frac (687651953942263055581576810886956490122719950772025749542690115808) (3417999855036784454303571116208906993623485261374121423008238031565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3417999855036784454303571116208906993623485261374121423008238031565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3417999855036784454303571116208906993623485261374121423008238031565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (687651953942263055581576810886956490122719950772025749542690115808 : Int) * 3417999855036784454303571116208906993623485261374121423008238031565 = (687651953942263055581576810886956490122719950772025749542690115808 : Int) * 3417999855036784454303571116208906993623485261374121423008238031565 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH3)) = q11EdgeS004G023082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082E0LogY ^ 2) 2 3 q11EdgeS004G023082E0LogH3 q11EdgeS004G023082E0LogH2 q11EdgeS004G023082E0LogH3_exact hBridge32
theorem q11EdgeS004G023082E0LogH1_exact : hsum (q11EdgeS004G023082E0LogY ^ 2) 1 5 = q11EdgeS004G023082E0LogH1 := by
  have hBridge1 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt2 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge6 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge8 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E0LogH1 = N3.frac (6541090988315792482403648952679226457296078962858962222634377766426339255525621291150687) (19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082E0LogH2 = N3.frac (687651953942263055581576810886956490122719950772025749542690115808) (3417999855036784454303571116208906993623485261374121423008238031565) := rfl
  have hInt19 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3417999855036784454303571116208906993623485261374121423008238031565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (47102318087918702449 : Int) * (687651953942263055581576810886956490122719950772025749542690115808 : Int) * (19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685 : Int) = (32390001068367295610778383997185486932532885576517125205629804117255213058736903213792 : Int) * 5712727849583871905649 * 3417999855036784454303571116208906993623485261374121423008238031565 := rfl
  have hBridge23 : ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH2) = N3.frac (32390001068367295610778383997185486932532885576517125205629804117255213058736903213792) (19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685 + (32390001068367295610778383997185486932532885576517125205629804117255213058736903213792 : Int) * 3) * (19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685 : Int) = (6541090988315792482403648952679226457296078962858962222634377766426339255525621291150687 : Int) * 3 * 19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH2)) = N3.frac (6541090988315792482403648952679226457296078962858962222634377766426339255525621291150687) (19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6541090988315792482403648952679226457296078962858962222634377766426339255525621291150687 : Int) * 19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685 = (6541090988315792482403648952679226457296078962858962222634377766426339255525621291150687 : Int) * 19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH2)) = q11EdgeS004G023082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082E0LogY ^ 2) 1 4 q11EdgeS004G023082E0LogH2 q11EdgeS004G023082E0LogH1 q11EdgeS004G023082E0LogH2_exact hBridge32
theorem q11EdgeS004G023082E0LogH0_exact : hsum (q11EdgeS004G023082E0LogY ^ 2) 0 6 = q11EdgeS004G023082E0LogH0 := by
  have hBridge1 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt2 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge6 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge8 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E0LogH0 = N3.frac (111855412731760891074799779021968568766582637513149156781267056752496208600449148502634003377333013060792992028) (111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082E0LogH1 = N3.frac (6541090988315792482403648952679226457296078962858962222634377766426339255525621291150687) (19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685) := rfl
  have hInt19 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (47102318087918702449 : Int) * (6541090988315792482403648952679226457296078962858962222634377766426339255525621291150687 : Int) * (111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565 : Int) = (308100548373668974221757572237541357168028723704195399190516881291066706954349614286235522385002447174932463 : Int) * 5712727849583871905649 * 19526102961742275560378611706046122911090638231847335292286243886927252127400653163810685 := rfl
  have hBridge23 : ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH1) = N3.frac (308100548373668974221757572237541357168028723704195399190516881291066706954349614286235522385002447174932463) (111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565 + (308100548373668974221757572237541357168028723704195399190516881291066706954349614286235522385002447174932463 : Int) * 1) * (111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565 : Int) = (111855412731760891074799779021968568766582637513149156781267056752496208600449148502634003377333013060792992028 : Int) * 1 * 111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH1)) = N3.frac (111855412731760891074799779021968568766582637513149156781267056752496208600449148502634003377333013060792992028) (111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111855412731760891074799779021968568766582637513149156781267056752496208600449148502634003377333013060792992028 : Int) * 111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565 = (111855412731760891074799779021968568766582637513149156781267056752496208600449148502634003377333013060792992028 : Int) * 111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082E0LogY ^ 2) * q11EdgeS004G023082E0LogH1)) = q11EdgeS004G023082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082E0LogY ^ 2) 0 5 q11EdgeS004G023082E0LogH1 q11EdgeS004G023082E0LogH0 q11EdgeS004G023082E0LogH1_exact hBridge32
theorem q11EdgeS004G023082E0LogP0_exact : (q11EdgeS004G023082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082E0LogP0 := by
  have hBridge1 : q11EdgeS004G023082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082E0LogP1_exact : (q11EdgeS004G023082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082E0LogP1 := by
  have hBridge1 : q11EdgeS004G023082E0LogP1 = N3.frac (47102318087918702449) (5712727849583871905649) := rfl
  have hBridge2 : q11EdgeS004G023082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt4 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge8 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge10 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (47102318087918702449 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 1 * 5712727849583871905649 := rfl
  have hBridge15 : (q11EdgeS004G023082E0LogP0 * (q11EdgeS004G023082E0LogY ^ 2)) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47102318087918702449 : Int) * 5712727849583871905649 = (47102318087918702449 : Int) * 5712727849583871905649 := rfl
  have hBridge19 : (q11EdgeS004G023082E0LogP0 * (q11EdgeS004G023082E0LogY ^ 2)) = q11EdgeS004G023082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E0LogY ^ 2) 0 q11EdgeS004G023082E0LogP0 q11EdgeS004G023082E0LogP1 q11EdgeS004G023082E0LogP0_exact hBridge19
theorem q11EdgeS004G023082E0LogP2_exact : (q11EdgeS004G023082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082E0LogP2 := by
  have hBridge1 : q11EdgeS004G023082E0LogP2 = N3.frac (2218628369255473369530051804315798597601) (32635259483411169392640391840208194758111201) := rfl
  have hBridge2 : q11EdgeS004G023082E0LogP1 = N3.frac (47102318087918702449) (5712727849583871905649) := rfl
  have hBridge3 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt4 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge8 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge10 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge9.trans hBridge8
  have hInt11 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32635259483411169392640391840208194758111201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47102318087918702449 : Int) * (47102318087918702449 : Int) * (32635259483411169392640391840208194758111201 : Int) = (2218628369255473369530051804315798597601 : Int) * 5712727849583871905649 * 5712727849583871905649 := rfl
  have hBridge15 : (q11EdgeS004G023082E0LogP1 * (q11EdgeS004G023082E0LogY ^ 2)) = N3.frac (2218628369255473369530051804315798597601) (32635259483411169392640391840208194758111201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32635259483411169392640391840208194758111201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32635259483411169392640391840208194758111201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2218628369255473369530051804315798597601 : Int) * 32635259483411169392640391840208194758111201 = (2218628369255473369530051804315798597601 : Int) * 32635259483411169392640391840208194758111201 := rfl
  have hBridge19 : (q11EdgeS004G023082E0LogP1 * (q11EdgeS004G023082E0LogY ^ 2)) = q11EdgeS004G023082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E0LogY ^ 2) 1 q11EdgeS004G023082E0LogP1 q11EdgeS004G023082E0LogP2 q11EdgeS004G023082E0LogP1_exact hBridge19
theorem q11EdgeS004G023082E0LogP3_exact : (q11EdgeS004G023082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082E0LogP3 := by
  have hBridge1 : q11EdgeS004G023082E0LogP3 = N3.frac (104502539167551657333618073483712565515352610050293804224849) (186436355729279152052922060884122199652190105165861168527722074449) := rfl
  have hBridge2 : q11EdgeS004G023082E0LogP2 = N3.frac (2218628369255473369530051804315798597601) (32635259483411169392640391840208194758111201) := rfl
  have hBridge3 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt4 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge8 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge10 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge9.trans hBridge8
  have hInt11 : (32635259483411169392640391840208194758111201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186436355729279152052922060884122199652190105165861168527722074449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2218628369255473369530051804315798597601 : Int) * (47102318087918702449 : Int) * (186436355729279152052922060884122199652190105165861168527722074449 : Int) = (104502539167551657333618073483712565515352610050293804224849 : Int) * 32635259483411169392640391840208194758111201 * 5712727849583871905649 := rfl
  have hBridge15 : (q11EdgeS004G023082E0LogP2 * (q11EdgeS004G023082E0LogY ^ 2)) = N3.frac (104502539167551657333618073483712565515352610050293804224849) (186436355729279152052922060884122199652190105165861168527722074449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186436355729279152052922060884122199652190105165861168527722074449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186436355729279152052922060884122199652190105165861168527722074449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104502539167551657333618073483712565515352610050293804224849 : Int) * 186436355729279152052922060884122199652190105165861168527722074449 = (104502539167551657333618073483712565515352610050293804224849 : Int) * 186436355729279152052922060884122199652190105165861168527722074449 := rfl
  have hBridge19 : (q11EdgeS004G023082E0LogP2 * (q11EdgeS004G023082E0LogY ^ 2)) = q11EdgeS004G023082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E0LogY ^ 2) 2 q11EdgeS004G023082E0LogP2 q11EdgeS004G023082E0LogP3 q11EdgeS004G023082E0LogP2_exact hBridge19
theorem q11EdgeS004G023082E0LogP4_exact : (q11EdgeS004G023082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082E0LogP4 := by
  have hBridge1 : q11EdgeS004G023082E0LogP4 = N3.frac (4922311840865201091392052904728373208723114416105639224355888998654758322955201) (1065060161549578666929742456693424886059489358100763743215613302923304661494581081662401) := rfl
  have hBridge2 : q11EdgeS004G023082E0LogP3 = N3.frac (104502539167551657333618073483712565515352610050293804224849) (186436355729279152052922060884122199652190105165861168527722074449) := rfl
  have hBridge3 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt4 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge8 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge10 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge9.trans hBridge8
  have hInt11 : (186436355729279152052922060884122199652190105165861168527722074449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1065060161549578666929742456693424886059489358100763743215613302923304661494581081662401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104502539167551657333618073483712565515352610050293804224849 : Int) * (47102318087918702449 : Int) * (1065060161549578666929742456693424886059489358100763743215613302923304661494581081662401 : Int) = (4922311840865201091392052904728373208723114416105639224355888998654758322955201 : Int) * 186436355729279152052922060884122199652190105165861168527722074449 * 5712727849583871905649 := rfl
  have hBridge15 : (q11EdgeS004G023082E0LogP3 * (q11EdgeS004G023082E0LogY ^ 2)) = N3.frac (4922311840865201091392052904728373208723114416105639224355888998654758322955201) (1065060161549578666929742456693424886059489358100763743215613302923304661494581081662401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1065060161549578666929742456693424886059489358100763743215613302923304661494581081662401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1065060161549578666929742456693424886059489358100763743215613302923304661494581081662401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4922311840865201091392052904728373208723114416105639224355888998654758322955201 : Int) * 1065060161549578666929742456693424886059489358100763743215613302923304661494581081662401 = (4922311840865201091392052904728373208723114416105639224355888998654758322955201 : Int) * 1065060161549578666929742456693424886059489358100763743215613302923304661494581081662401 := rfl
  have hBridge19 : (q11EdgeS004G023082E0LogP3 * (q11EdgeS004G023082E0LogY ^ 2)) = q11EdgeS004G023082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E0LogY ^ 2) 3 q11EdgeS004G023082E0LogP3 q11EdgeS004G023082E0LogP4 q11EdgeS004G023082E0LogP3_exact hBridge19
theorem q11EdgeS004G023082E0LogP5_exact : (q11EdgeS004G023082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082E0LogP5 := by
  have hBridge1 : q11EdgeS004G023082E0LogP5 = N3.frac (231852298056361367038912592063987493034036498483343007917058497104426557294582835529822563075987249) (6084398846366575750940619351803510585968069570333361529931447629338462285099716303000787337542618760742803249) := rfl
  have hBridge2 : q11EdgeS004G023082E0LogP4 = N3.frac (4922311840865201091392052904728373208723114416105639224355888998654758322955201) (1065060161549578666929742456693424886059489358100763743215613302923304661494581081662401) := rfl
  have hBridge3 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt4 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge8 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge10 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge9.trans hBridge8
  have hInt11 : (1065060161549578666929742456693424886059489358100763743215613302923304661494581081662401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6084398846366575750940619351803510585968069570333361529931447629338462285099716303000787337542618760742803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4922311840865201091392052904728373208723114416105639224355888998654758322955201 : Int) * (47102318087918702449 : Int) * (6084398846366575750940619351803510585968069570333361529931447629338462285099716303000787337542618760742803249 : Int) = (231852298056361367038912592063987493034036498483343007917058497104426557294582835529822563075987249 : Int) * 1065060161549578666929742456693424886059489358100763743215613302923304661494581081662401 * 5712727849583871905649 := rfl
  have hBridge15 : (q11EdgeS004G023082E0LogP4 * (q11EdgeS004G023082E0LogY ^ 2)) = N3.frac (231852298056361367038912592063987493034036498483343007917058497104426557294582835529822563075987249) (6084398846366575750940619351803510585968069570333361529931447629338462285099716303000787337542618760742803249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6084398846366575750940619351803510585968069570333361529931447629338462285099716303000787337542618760742803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6084398846366575750940619351803510585968069570333361529931447629338462285099716303000787337542618760742803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231852298056361367038912592063987493034036498483343007917058497104426557294582835529822563075987249 : Int) * 6084398846366575750940619351803510585968069570333361529931447629338462285099716303000787337542618760742803249 = (231852298056361367038912592063987493034036498483343007917058497104426557294582835529822563075987249 : Int) * 6084398846366575750940619351803510585968069570333361529931447629338462285099716303000787337542618760742803249 := rfl
  have hBridge19 : (q11EdgeS004G023082E0LogP4 * (q11EdgeS004G023082E0LogY ^ 2)) = q11EdgeS004G023082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E0LogY ^ 2) 4 q11EdgeS004G023082E0LogP4 q11EdgeS004G023082E0LogP5 q11EdgeS004G023082E0LogP4_exact hBridge19
theorem q11EdgeS004G023082E0LogP6_exact : (q11EdgeS004G023082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082E0LogP6 := by
  have hBridge1 : q11EdgeS004G023082E0LogP6 = N3.frac (10920780692465668238115675345915247631105007143685855201548680651079296187585866968023279606109384755187439121749072801) (34758514737614319304323193879676655925603942530050180045320976365688003422600418441764406587928624218803677863478780724755898653601) := rfl
  have hBridge2 : q11EdgeS004G023082E0LogP5 = N3.frac (231852298056361367038912592063987493034036498483343007917058497104426557294582835529822563075987249) (6084398846366575750940619351803510585968069570333361529931447629338462285099716303000787337542618760742803249) := rfl
  have hBridge3 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hInt4 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge8 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge10 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge9.trans hBridge8
  have hInt11 : (6084398846366575750940619351803510585968069570333361529931447629338462285099716303000787337542618760742803249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34758514737614319304323193879676655925603942530050180045320976365688003422600418441764406587928624218803677863478780724755898653601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231852298056361367038912592063987493034036498483343007917058497104426557294582835529822563075987249 : Int) * (47102318087918702449 : Int) * (34758514737614319304323193879676655925603942530050180045320976365688003422600418441764406587928624218803677863478780724755898653601 : Int) = (10920780692465668238115675345915247631105007143685855201548680651079296187585866968023279606109384755187439121749072801 : Int) * 6084398846366575750940619351803510585968069570333361529931447629338462285099716303000787337542618760742803249 * 5712727849583871905649 := rfl
  have hBridge15 : (q11EdgeS004G023082E0LogP5 * (q11EdgeS004G023082E0LogY ^ 2)) = N3.frac (10920780692465668238115675345915247631105007143685855201548680651079296187585866968023279606109384755187439121749072801) (34758514737614319304323193879676655925603942530050180045320976365688003422600418441764406587928624218803677863478780724755898653601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34758514737614319304323193879676655925603942530050180045320976365688003422600418441764406587928624218803677863478780724755898653601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34758514737614319304323193879676655925603942530050180045320976365688003422600418441764406587928624218803677863478780724755898653601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10920780692465668238115675345915247631105007143685855201548680651079296187585866968023279606109384755187439121749072801 : Int) * 34758514737614319304323193879676655925603942530050180045320976365688003422600418441764406587928624218803677863478780724755898653601 = (10920780692465668238115675345915247631105007143685855201548680651079296187585866968023279606109384755187439121749072801 : Int) * 34758514737614319304323193879676655925603942530050180045320976365688003422600418441764406587928624218803677863478780724755898653601 := rfl
  have hBridge19 : (q11EdgeS004G023082E0LogP5 * (q11EdgeS004G023082E0LogY ^ 2)) = q11EdgeS004G023082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E0LogY ^ 2) 5 q11EdgeS004G023082E0LogP5 q11EdgeS004G023082E0LogP6 q11EdgeS004G023082E0LogP5_exact hBridge19
def q11EdgeS004G023082E0LogPositive : QI := ⟨((1724475820907 : Rat) / 1099511627776), ((431118955227 : Rat) / 274877906944)⟩
theorem q11EdgeS004G023082E0LogPositive_exact : logPos q11EdgeS004G023082E0LogArgument q11EdgeS004G023082E0LogK = q11EdgeS004G023082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082E0LogArgument q11EdgeS004G023082E0LogK q11EdgeS004G023082E0LogDown q11EdgeS004G023082E0LogUp q11EdgeS004G023082E0LogY q11EdgeS004G023082E0LogH0 q11EdgeS004G023082E0LogP6 q11EdgeS004G023082E0LogPositive
    q11EdgeS004G023082E0LogDown_exact q11EdgeS004G023082E0LogUp_exact q11EdgeS004G023082E0LogY_exact q11EdgeS004G023082E0LogH0_exact q11EdgeS004G023082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082E0LogDown = N3.frac (41222851225) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G023082E0LogUp = N3.frac (1319131239201) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082E0LogY = N3.frac (6863112857) (75582589593) := rfl
  have hBridge7 : q11EdgeS004G023082E0LogH0 = N3.frac (111855412731760891074799779021968568766582637513149156781267056752496208600449148502634003377333013060792992028) (111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565) := rfl
  have hBridge8 : q11EdgeS004G023082E0LogP6 = N3.frac (10920780692465668238115675345915247631105007143685855201548680651079296187585866968023279606109384755187439121749072801) (34758514737614319304323193879676655925603942530050180045320976365688003422600418441764406587928624218803677863478780724755898653601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (41222851225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41222851224 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (75582589593 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75582589592 rfl
  have hInt15 : (0 : Int) * 75582589593 ≤ (6863112857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6863112857 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G023082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6863112857 : Int) * (111855412731760891074799779021968568766582637513149156781267056752496208600449148502634003377333013060792992028 : Int) * (8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045 : Int) = (767676321244389663785234912106431369751821931469464484464222673948605396089496527063129726944355624308077306202865303996 : Int) * 75582589593 * 111547312183387222100578021449731027409414608789444961382076539871205141893494798888347767854948010613618059565 := rfl
  have hBridge21 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogH0) = N3.frac (767676321244389663785234912106431369751821931469464484464222673948605396089496527063129726944355624308077306202865303996) (8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (767676321244389663785234912106431369751821931469464484464222673948605396089496527063129726944355624308077306202865303996 : Int) * (8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045 : Int) = (1535352642488779327570469824212862739503643862938928968928445347897210792178993054126259453888711248616154612405730607992 : Int) * 1 * 8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogH0)) = N3.frac (1535352642488779327570469824212862739503643862938928968928445347897210792178993054126259453888711248616154612405730607992) (8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34758514737614319304323193879676655925603942530050180045320976365688003422600418441764406587928624218803677863478780724755898653601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2627138554275345175898717233638570108367594328911540828061253496601849049773986767913947713930594672306958617394295766783264183041025654574393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6863112857 : Int) * (10920780692465668238115675345915247631105007143685855201548680651079296187585866968023279606109384755187439121749072801 : Int) * (2627138554275345175898717233638570108367594328911540828061253496601849049773986767913947713930594672306958617394295766783264183041025654574393 : Int) = (74950550378938490716108228919788858449375567644907239202789076487809448591531647379732178139995214261686710881380849868372102457 : Int) * 75582589593 * 34758514737614319304323193879676655925603942530050180045320976365688003422600418441764406587928624218803677863478780724755898653601 := rfl
  have hBridge31 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogP6) = N3.frac (74950550378938490716108228919788858449375567644907239202789076487809448591531647379732178139995214261686710881380849868372102457) (2627138554275345175898717233638570108367594328911540828061253496601849049773986767913947713930594672306958617394295766783264183041025654574393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (75582589593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6863112857 : Int) * (6863112857 : Int) * (5712727849583871905649 : Int) = (47102318087918702449 : Int) * 75582589593 * 75582589593 := rfl
  have hBridge36 : (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) = N3.frac (47102318087918702449) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G023082E0LogY ^ 2) = (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogY) := pow_two q11EdgeS004G023082E0LogY
  have hBridge38 : (q11EdgeS004G023082E0LogY ^ 2) = N3.frac (47102318087918702449) (5712727849583871905649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5712727849583871905649 - (47102318087918702449 : Int) * 1) * (5712727849583871905649 : Int) = (5665625531495953203200 : Int) * 1 * 5712727849583871905649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G023082E0LogY ^ 2)) = N3.frac (5665625531495953203200) (5712727849583871905649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2627138554275345175898717233638570108367594328911540828061253496601849049773986767913947713930594672306958617394295766783264183041025654574393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5712727849583871905649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2605477393599972551873952767668115949591137294483682681727408538137664758435035498085661620914958055805938377175571963989573870042294412902400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5665625531495953203200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (74950550378938490716108228919788858449375567644907239202789076487809448591531647379732178139995214261686710881380849868372102457 : Int) * 5712727849583871905649 * (2605477393599972551873952767668115949591137294483682681727408538137664758435035498085661620914958055805938377175571963989573870042294412902400 : Int) = (74950550378938490716108228919788858449375567644907239202789076487809448591531647379732178139995214261686710881380849868372102457 : Int) * 2627138554275345175898717233638570108367594328911540828061253496601849049773986767913947713930594672306958617394295766783264183041025654574393 * (5665625531495953203200 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogP6) / ((1 : Rat) - (q11EdgeS004G023082E0LogY ^ 2))) = N3.frac (74950550378938490716108228919788858449375567644907239202789076487809448591531647379732178139995214261686710881380849868372102457) (2605477393599972551873952767668115949591137294483682681727408538137664758435035498085661620914958055805938377175571963989573870042294412902400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2605477393599972551873952767668115949591137294483682681727408538137664758435035498085661620914958055805938377175571963989573870042294412902400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1302738696799986275936976383834057974795568647241841340863704269068832379217517749042830810457479027902969188587785981994786935021147206451200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (74950550378938490716108228919788858449375567644907239202789076487809448591531647379732178139995214261686710881380849868372102457 : Int) * (1302738696799986275936976383834057974795568647241841340863704269068832379217517749042830810457479027902969188587785981994786935021147206451200 : Int) = (74950550378938490716108228919788858449375567644907239202789076487809448591531647379732178139995214261686710881380849868372102457 : Int) * 1 * 2605477393599972551873952767668115949591137294483682681727408538137664758435035498085661620914958055805938377175571963989573870042294412902400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogP6) / ((1 : Rat) - (q11EdgeS004G023082E0LogY ^ 2)))) = N3.frac (74950550378938490716108228919788858449375567644907239202789076487809448591531647379732178139995214261686710881380849868372102457) (1302738696799986275936976383834057974795568647241841340863704269068832379217517749042830810457479027902969188587785981994786935021147206451200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G023082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G023082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G023082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G023082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1319131239201 : Int) * 34359738368 - (41222851225 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS004G023082E0LogUp - q11EdgeS004G023082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1319131239200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (41222851225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1319131239200 : Int) = (1 : Int) * 1099511627776 * (41222851225 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G023082E0LogUp - q11EdgeS004G023082E0LogDown) / q11EdgeS004G023082E0LogDown) = N3.frac (1) (1319131239200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1302738696799986275936976383834057974795568647241841340863704269068832379217517749042830810457479027902969188587785981994786935021147206451200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1535352642488779327570469824212862739503643862938928968928445347897210792178993054126259453888711248616154612405730607992 : Int) * 1302738696799986275936976383834057974795568647241841340863704269068832379217517749042830810457479027902969188587785981994786935021147206451200 - (74950550378938490716108228919788858449375567644907239202789076487809448591531647379732178139995214261686710881380849868372102457 : Int) * 8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045) * (14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200 : Int) = (2609619939339437524063479846189720919055209462066162872371832799359354431081773569882347623606763656911548961991232479371316129698022682865293 : Int) * 8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045 * 1302738696799986275936976383834057974795568647241841340863704269068832379217517749042830810457479027902969188587785981994786935021147206451200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogP6) / ((1 : Rat) - (q11EdgeS004G023082E0LogY ^ 2))))) = N3.frac (2609619939339437524063479846189720919055209462066162872371832799359354431081773569882347623606763656911548961991232479371316129698022682865293) (14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G023082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (273325455947873097139487080043308977561020948785023779859557093806403277805189041890547540951390634668973180283844867743352056221630464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2609619939339437524063479846189720919055209462066162872371832799359354431081773569882347623606763656911548961991232479371316129698022682865293 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200) * (273325455947873097139487080043308977561020948785023779859557093806403277805189041890547540951390634668973180283844867743352056221630464000000000000000000000 : Int) = (428684088565652696023604264699459292441767727011183982177247324690062068298918648618716898415584896040948359080022036846386204039489166505428438921998824601 : Int) * 14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogP6) / ((1 : Rat) - (q11EdgeS004G023082E0LogY ^ 2))))) + ((q11EdgeS004G023082E0LogK : Rat) * L2.lo)) = N3.frac (428684088565652696023604264699459292441767727011183982177247324690062068298918648618716898415584896040948359080022036846386204039489166505428438921998824601) (273325455947873097139487080043308977561020948785023779859557093806403277805189041890547540951390634668973180283844867743352056221630464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1302738696799986275936976383834057974795568647241841340863704269068832379217517749042830810457479027902969188587785981994786935021147206451200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1535352642488779327570469824212862739503643862938928968928445347897210792178993054126259453888711248616154612405730607992 : Int) * 1302738696799986275936976383834057974795568647241841340863704269068832379217517749042830810457479027902969188587785981994786935021147206451200 + (74950550378938490716108228919788858449375567644907239202789076487809448591531647379732178139995214261686710881380849868372102457 : Int) * 8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045) * (14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200 : Int) = (2609619939341086436171816492985475300091444816952049134860020758621815790764505377751361319849117764830628856704989587010706508395126869119347 : Int) * 8431034716959205160628327963310971124924018360511269066403225179198799318047348300858061967638173440560901892954423107045 * 1302738696799986275936976383834057974795568647241841340863704269068832379217517749042830810457479027902969188587785981994786935021147206451200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogP6) / ((1 : Rat) - (q11EdgeS004G023082E0LogY ^ 2))))) = N3.frac (2609619939341086436171816492985475300091444816952049134860020758621815790764505377751361319849117764830628856704989587010706508395126869119347) (14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1319131239200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2609619939341086436171816492985475300091444816952049134860020758621815790764505377751361319849117764830628856704989587010706508395126869119347 : Int) * 1319131239200 + (1 : Int) * 14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200) * (14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200 : Int) = (2609619939351949741686050613804791228715519689609913831663010590165713282112580152517405458908629728297313066291505049068657630414118363779443 : Int) * 14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200 * 1319131239200 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogP6) / ((1 : Rat) - (q11EdgeS004G023082E0LogY ^ 2))))) + ((q11EdgeS004G023082E0LogUp - q11EdgeS004G023082E0LogDown) / q11EdgeS004G023082E0LogDown)) = N3.frac (2609619939351949741686050613804791228715519689609913831663010590165713282112580152517405458908629728297313066291505049068657630414118363779443) (14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G023082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (273325455947873097139487080043308977561020948785023779859557093806403277805189041890547540951390634668973180283844867743352056221630464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2609619939351949741686050613804791228715519689609913831663010590165713282112580152517405458908629728297313066291505049068657630414118363779443 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200) * (273325455947873097139487080043308977561020948785023779859557093806403277805189041890547540951390634668973180283844867743352056221630464000000000000000000000 : Int) = (428684088565891347635909543838876368700063238409272441854689499621505842723086435723410733629144074619605631078052453493557354683124477107960545561297554279 : Int) * 14330125664799849035306740222174637722751255119660254749500746959757156171392695239471138915032269306932661074465645801942656285232619270963200 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogP6) / ((1 : Rat) - (q11EdgeS004G023082E0LogY ^ 2))))) + ((q11EdgeS004G023082E0LogUp - q11EdgeS004G023082E0LogDown) / q11EdgeS004G023082E0LogDown)) + ((q11EdgeS004G023082E0LogK : Rat) * L2.hi)) = N3.frac (428684088565891347635909543838876368700063238409272441854689499621505842723086435723410733629144074619605631078052453493557354683124477107960545561297554279) (273325455947873097139487080043308977561020948785023779859557093806403277805189041890547540951390634668973180283844867743352056221630464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (273325455947873097139487080043308977561020948785023779859557093806403277805189041890547540951390634668973180283844867743352056221630464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1724475820907 : Int) * 273325455947873097139487080043308977561020948785023779859557093806403277805189041890547540951390634668973180283844867743352056221630464000000000000000000000 ≤ (428684088565652696023604264699459292441767727011183982177247324690062068298918648618716898415584896040948359080022036846386204039489166505428438921998824601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3219858518511755552395867512803875892616559897206009678841579618384444844809031578219869093608970081294002965263121905788911501809571409522332604223717376 rfl
  have hInt114 : (428684088565652696023604264699459292441767727011183982177247324690062068298918648618716898415584896040948359080022036846386204039489166505428438921998824601 : Int) * 1099511627776 < ((1724475820907 : Int)+1) * 273325455947873097139487080043308977561020948785023779859557093806403277805189041890547540951390634668973180283844867743352056221630464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270105597429361341587091212530505101668404388887817770180715514188018832960380010312327671857781664587679177318581745837563144719820892590477667395776282623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogP6) / ((1 : Rat) - (q11EdgeS004G023082E0LogY ^ 2))))) + ((q11EdgeS004G023082E0LogK : Rat) * L2.lo))) = N3.frac (1724475820907) 1099511627776 := root129_rdn_cert (1724475820907 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (273325455947873097139487080043308977561020948785023779859557093806403277805189041890547540951390634668973180283844867743352056221630464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1724475820908 : Int)-1) * 273325455947873097139487080043308977561020948785023779859557093806403277805189041890547540951390634668973180283844867743352056221630464000000000000000000000 < (428684088565891347635909543838876368700063238409272441854689499621505842723086435723410733629144074619605631078052453493557354683124477107960545561297554279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265620081235656093970921828042025036439220394682191676664327202556465118470549917350980894618536157055301276655903231756159366203237489687285491991004053503 rfl
  have hInt118 : (428684088565891347635909543838876368700063238409272441854689499621505842723086435723410733629144074619605631078052453493557354683124477107960545561297554279 : Int) * 1099511627776 ≤ (1724475820908 : Int) * 273325455947873097139487080043308977561020948785023779859557093806403277805189041890547540951390634668973180283844867743352056221630464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7705374712217003168565252001283941121800554102832103195229891249938159334639124539566646332854477613671903627941635987192690018392974312714508008995946496 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogP6) / ((1 : Rat) - (q11EdgeS004G023082E0LogY ^ 2))))) + ((q11EdgeS004G023082E0LogUp - q11EdgeS004G023082E0LogDown) / q11EdgeS004G023082E0LogDown)) + ((q11EdgeS004G023082E0LogK : Rat) * L2.hi))) = N3.frac (1724475820908) 1099511627776 := root129_rup_cert (1724475820908 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G023082E0LogPositive.lo = N3.frac (1724475820907) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G023082E0LogPositive.hi = N3.frac (431118955227) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1724475820907 : Int) * 1099511627776 = (1724475820907 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogP6) / ((1 : Rat) - (q11EdgeS004G023082E0LogY ^ 2))))) + ((q11EdgeS004G023082E0LogK : Rat) * L2.lo))) = q11EdgeS004G023082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1724475820908 : Int) * 274877906944 = (431118955227 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082E0LogY * q11EdgeS004G023082E0LogP6) / ((1 : Rat) - (q11EdgeS004G023082E0LogY ^ 2))))) + ((q11EdgeS004G023082E0LogUp - q11EdgeS004G023082E0LogDown) / q11EdgeS004G023082E0LogDown)) + ((q11EdgeS004G023082E0LogK : Rat) * L2.hi))) = q11EdgeS004G023082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G023082E0LogValue : QI := ⟨((1724475820907 : Rat) / 1099511627776), ((431118955227 : Rat) / 274877906944)⟩
theorem q11EdgeS004G023082E0LogValue_exact : logI q11EdgeS004G023082E0LogArgument = q11EdgeS004G023082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082E0LogArgument q11EdgeS004G023082E0LogK q11EdgeS004G023082E0LogPositive q11EdgeS004G023082E0LogValue q11EdgeS004G023082E0LogK_exact q11EdgeS004G023082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082E0LogArgument = N3.frac (640013019850811827446358044190659240688001) (133364622173725147400178332603100025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt7 : (0 : Int) * 133364622173725147400178332603100025000000 < (640013019850811827446358044190659240688001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640013019850811827446358044190659240688000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082E0LogPositive.lo = N3.frac (1724475820907) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G023082E0LogPositive.hi = N3.frac (431118955227) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G023082E0LogValue.lo = N3.frac (1724475820907) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G023082E0LogValue.hi = N3.frac (431118955227) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1724475820907 : Int) * 1099511627776 = (1724475820907 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G023082E0LogPositive.lo = q11EdgeS004G023082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (431118955227 : Int) * 274877906944 = (431118955227 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G023082E0LogPositive.hi = q11EdgeS004G023082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082E0AtanMagnitude : Rat := ((15831612335796858383 : Rat) / 6252183762500000000)
def q11EdgeS004G023082E0AtanReduced : Rat := ((6252183762500000000 : Rat) / 15831612335796858383)
def q11EdgeS004G023082E0AtanRatio : Rat := ((-3327244810796858383 : Rat) / 37915408434093716766)
def q11EdgeS004G023082E0AtanDown : Rat := ((-96487009083 : Rat) / 1099511627776)
def q11EdgeS004G023082E0AtanUp : Rat := ((-48243504541 : Rat) / 549755813888)
def q11EdgeS004G023082E0AtanIndex : Nat := 2
theorem q11EdgeS004G023082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082E0AtanArgument = q11EdgeS004G023082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082E0AtanArgument = N3.frac (15831612335796858383) (6252183762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6252183762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6252183762499999999 rfl
  have hInt5 : (0 : Int) * 6252183762500000000 ≤ (15831612335796858383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15831612335796858383 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082E0AtanMagnitude = N3.frac (15831612335796858383) (6252183762500000000) := rfl
  have hInt8 : (6252183762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6252183762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15831612335796858383 : Int) * 6252183762500000000 = (15831612335796858383 : Int) * 6252183762500000000 := rfl
  have hBridge11 : q11EdgeS004G023082E0AtanArgument = q11EdgeS004G023082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082E0AtanMagnitude = q11EdgeS004G023082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G023082E0AtanMagnitude = N3.frac (15831612335796858383) (6252183762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6252183762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6252183762499999999 rfl
  have hInt5 : (1 : Int) * 6252183762500000000 < (15831612335796858383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9579428573296858382 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6252183762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15831612335796858383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15831612335796858383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6252183762500000000 * (15831612335796858383 : Int) = (6252183762500000000 : Int) * 1 * (15831612335796858383 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082E0AtanMagnitude) = N3.frac (6252183762500000000) (15831612335796858383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082E0AtanReduced = N3.frac (6252183762500000000) (15831612335796858383) := rfl
  have hInt14 : (15831612335796858383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15831612335796858383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6252183762500000000 : Int) * 15831612335796858383 = (6252183762500000000 : Int) * 15831612335796858383 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082E0AtanMagnitude) = q11EdgeS004G023082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082E0AtanIndex_exact : atIdx q11EdgeS004G023082E0AtanReduced = q11EdgeS004G023082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G023082E0AtanReduced = N3.frac (6252183762500000000) (15831612335796858383) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (15831612335796858383 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15831612335796858382 rfl
  have hInt12 : (1 : Int) * 15831612335796858383 ≤ (6252183762500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34185857764203141617 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (15831612335796858383 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15831612335796858382 rfl
  have hInt24 : (3 : Int) * 15831612335796858383 ≤ (6252183762500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2522633092609424851 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (15831612335796858383 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15831612335796858382 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (6252183762500000000 : Int) * 8 < (5 : Int) * 15831612335796858383 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29140591578984291914 rfl
  have hBridge37 : q11EdgeS004G023082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G023082E0AtanIndex]
theorem q11EdgeS004G023082E0AtanRatio_exact : (q11EdgeS004G023082E0AtanReduced - (q11EdgeS004G023082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082E0AtanReduced * ((q11EdgeS004G023082E0AtanIndex : Rat) / 4)) = q11EdgeS004G023082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G023082E0AtanReduced = N3.frac (6252183762500000000) (15831612335796858383) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G023082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G023082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G023082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15831612335796858383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31663224671593716766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6252183762500000000 : Int) * 2 - (1 : Int) * 15831612335796858383) * (31663224671593716766 : Int) = (-3327244810796858383 : Int) * 15831612335796858383 * 2 := rfl
  have hBridge16 : (q11EdgeS004G023082E0AtanReduced - ((q11EdgeS004G023082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3327244810796858383) (31663224671593716766) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15831612335796858383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15831612335796858383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6252183762500000000 : Int) * (1 : Int) * (15831612335796858383 : Int) = (3126091881250000000 : Int) * 15831612335796858383 * 2 := rfl
  have hBridge22 : (q11EdgeS004G023082E0AtanReduced * ((q11EdgeS004G023082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (3126091881250000000) (15831612335796858383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15831612335796858383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15831612335796858383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 15831612335796858383 + (3126091881250000000 : Int) * 1) * (15831612335796858383 : Int) = (18957704217046858383 : Int) * 1 * 15831612335796858383 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082E0AtanReduced * ((q11EdgeS004G023082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (18957704217046858383) (15831612335796858383) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31663224671593716766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15831612335796858383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37915408434093716766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18957704217046858383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3327244810796858383 : Int) * 15831612335796858383 * (37915408434093716766 : Int) = (-3327244810796858383 : Int) * 31663224671593716766 * (18957704217046858383 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082E0AtanReduced - ((q11EdgeS004G023082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082E0AtanReduced * ((q11EdgeS004G023082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3327244810796858383) (37915408434093716766) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082E0AtanRatio = N3.frac (-3327244810796858383) (37915408434093716766) := rfl
  have hInt35 : (37915408434093716766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (37915408434093716766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3327244810796858383 : Int) * 37915408434093716766 = (-3327244810796858383 : Int) * 37915408434093716766 := rfl
  have hBridge38 : ((q11EdgeS004G023082E0AtanReduced - ((q11EdgeS004G023082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082E0AtanReduced * ((q11EdgeS004G023082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082E0AtanDown_exact : rdn q11EdgeS004G023082E0AtanRatio = q11EdgeS004G023082E0AtanDown := by
  have hBridge1 : q11EdgeS004G023082E0AtanRatio = N3.frac (-3327244810796858383) (37915408434093716766) := rfl
  have hInt2 : 0 < (37915408434093716766 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-96487009083 : Int) * 37915408434093716766 ≤ (-3327244810796858383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37552356114990139370 rfl
  have hInt4 : (-3327244810796858383 : Int) * 1099511627776 < ((-96487009083 : Int)+1) * 37915408434093716766 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363052319103577395 rfl
  have hBridge5 : (rdn q11EdgeS004G023082E0AtanRatio) = N3.frac (-96487009083) 1099511627776 := root129_rdn_cert (-96487009083 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96487009083 : Int) * 1099511627776 = (-96487009083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082E0AtanRatio) = q11EdgeS004G023082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082E0AtanUp_exact : rup q11EdgeS004G023082E0AtanRatio = q11EdgeS004G023082E0AtanUp := by
  have hBridge1 : q11EdgeS004G023082E0AtanRatio = N3.frac (-3327244810796858383) (37915408434093716766) := rfl
  have hInt2 : 0 < (37915408434093716766 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-96487009082 : Int)-1) * 37915408434093716766 < (-3327244810796858383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37552356114990139369 rfl
  have hInt4 : (-3327244810796858383 : Int) * 1099511627776 ≤ (-96487009082 : Int) * 37915408434093716766 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363052319103577396 rfl
  have hBridge5 : (rup q11EdgeS004G023082E0AtanRatio) = N3.frac (-96487009082) 1099511627776 := root129_rup_cert (-96487009082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082E0AtanUp = N3.frac (-48243504541) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96487009082 : Int) * 549755813888 = (-48243504541 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082E0AtanRatio) = q11EdgeS004G023082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082E0AtanH0 : Rat := ((991625958740461793187439985637670619665634849492695528961380957819146719541832957923603645797614825361398753790289156693877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G023082E0AtanH1 : Rat := ((818576090985612535239210973722091104139749034361608501480918744721015189285573270859242701975680841 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G023082E0AtanH2 : Rat := ((135303336718924120431307279330806140278833700775876586108483959709692146757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G023082E0AtanH3 : Rat := ((15980833740766922197705400194691143238714925408791 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G023082E0AtanH4 : Rat := ((13214396329464874601259935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G023082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082E0AtanP1 : Rat := ((9309742921782924500889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G023082E0AtanP2 : Rat := ((86671313269687263901270622687630289761790321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G023082E0AtanP3 : Rat := ((806887645234101463671777086214450413615637401581975774771996095369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G023082E0AtanP4 : Rat := ((7511916543892267596132474783882596866603817626780095692896250280383042753590031169283041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G023082E0AtanP5 : Rat := ((69934011873525087550578669566550456720857332755850005128592242935760752817303660069995766961239638942897123449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G023082E0AtanP6 : Rat := ((651067672031433182481150027414348085259839596972328229427774984526962098354201079133035824630420764685703718788681152476982143246161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G023082E0AtanH6_exact : hsum (-q11EdgeS004G023082E0AtanDown ^ 2) 6 0 = q11EdgeS004G023082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96487009083 : Int) * (-96487009083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0AtanDown ^ 2) = (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) := pow_two q11EdgeS004G023082E0AtanDown
  have hBridge8 : (q11EdgeS004G023082E0AtanDown ^ 2) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E0AtanDown ^ 2)) = N3.frac (-9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082E0AtanH5_exact : hsum (-q11EdgeS004G023082E0AtanDown ^ 2) 5 1 = q11EdgeS004G023082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96487009083 : Int) * (-96487009083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0AtanDown ^ 2) = (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) := pow_two q11EdgeS004G023082E0AtanDown
  have hBridge8 : (q11EdgeS004G023082E0AtanDown ^ 2) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E0AtanDown ^ 2)) = N3.frac (-9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9309742921782924500889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH6)) = q11EdgeS004G023082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082E0AtanDown ^ 2) 5 0 q11EdgeS004G023082E0AtanH6 q11EdgeS004G023082E0AtanH5 q11EdgeS004G023082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b2af5b702f50652d : q11EdgeS004G023082E0AtanH4 = N3.frac (13214396329464874601259935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanH4_exact : hsum (-q11EdgeS004G023082E0AtanDown ^ 2) 4 2 = q11EdgeS004G023082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96487009083 : Int) * (-96487009083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0AtanDown ^ 2) = (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) := pow_two q11EdgeS004G023082E0AtanDown
  have hBridge8 : (q11EdgeS004G023082E0AtanDown ^ 2) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E0AtanDown ^ 2)) = N3.frac (-9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E0AtanH4 = N3.frac (13214396329464874601259935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2af5b702f50652d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9309742921782924500889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9309742921782924500889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH5) = N3.frac (-9309742921782924500889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9309742921782924500889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13214396329464874601259935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH5)) = N3.frac (13214396329464874601259935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13214396329464874601259935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13214396329464874601259935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH5)) = q11EdgeS004G023082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082E0AtanDown ^ 2) 4 1 q11EdgeS004G023082E0AtanH5 q11EdgeS004G023082E0AtanH4 q11EdgeS004G023082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8f3c1fa6affab2ed : q11EdgeS004G023082E0AtanH3 = N3.frac (15980833740766922197705400194691143238714925408791) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanH3_exact : hsum (-q11EdgeS004G023082E0AtanDown ^ 2) 3 3 = q11EdgeS004G023082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96487009083 : Int) * (-96487009083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0AtanDown ^ 2) = (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) := pow_two q11EdgeS004G023082E0AtanDown
  have hBridge8 : (q11EdgeS004G023082E0AtanDown ^ 2) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E0AtanDown ^ 2)) = N3.frac (-9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E0AtanH3 = N3.frac (15980833740766922197705400194691143238714925408791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f3c1fa6affab2ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082E0AtanH4 = N3.frac (13214396329464874601259935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2af5b702f50652d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9309742921782924500889 : Int) * (13214396329464874601259935 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13669181410429986076447566455424282500047509135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH4) = N3.frac (-13669181410429986076447566455424282500047509135) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13669181410429986076447566455424282500047509135 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15980833740766922197705400194691143238714925408791 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH4)) = N3.frac (15980833740766922197705400194691143238714925408791) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15980833740766922197705400194691143238714925408791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15980833740766922197705400194691143238714925408791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH4)) = q11EdgeS004G023082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082E0AtanDown ^ 2) 3 2 q11EdgeS004G023082E0AtanH4 q11EdgeS004G023082E0AtanH3 q11EdgeS004G023082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3ab0abd0aec8babe : q11EdgeS004G023082E0AtanH2 = N3.frac (135303336718924120431307279330806140278833700775876586108483959709692146757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanH2_exact : hsum (-q11EdgeS004G023082E0AtanDown ^ 2) 2 4 = q11EdgeS004G023082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96487009083 : Int) * (-96487009083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0AtanDown ^ 2) = (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) := pow_two q11EdgeS004G023082E0AtanDown
  have hBridge8 : (q11EdgeS004G023082E0AtanDown ^ 2) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E0AtanDown ^ 2)) = N3.frac (-9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E0AtanH2 = N3.frac (135303336718924120431307279330806140278833700775876586108483959709692146757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ab0abd0aec8babe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082E0AtanH3 = N3.frac (15980833740766922197705400194691143238714925408791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f3c1fa6affab2ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9309742921782924500889 : Int) * (15980833740766922197705400194691143238714925408791 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-148777453802294589321325645279717087976511856709214733375943557967915199 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH3) = N3.frac (-148777453802294589321325645279717087976511856709214733375943557967915199) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-148777453802294589321325645279717087976511856709214733375943557967915199 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135303336718924120431307279330806140278833700775876586108483959709692146757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH3)) = N3.frac (135303336718924120431307279330806140278833700775876586108483959709692146757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135303336718924120431307279330806140278833700775876586108483959709692146757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135303336718924120431307279330806140278833700775876586108483959709692146757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH3)) = q11EdgeS004G023082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082E0AtanDown ^ 2) 2 3 q11EdgeS004G023082E0AtanH3 q11EdgeS004G023082E0AtanH2 q11EdgeS004G023082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5ec45fb0622ab2d7 : q11EdgeS004G023082E0AtanH1 = N3.frac (818576090985612535239210973722091104139749034361608501480918744721015189285573270859242701975680841) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanH1_exact : hsum (-q11EdgeS004G023082E0AtanDown ^ 2) 1 5 = q11EdgeS004G023082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96487009083 : Int) * (-96487009083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0AtanDown ^ 2) = (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) := pow_two q11EdgeS004G023082E0AtanDown
  have hBridge8 : (q11EdgeS004G023082E0AtanDown ^ 2) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E0AtanDown ^ 2)) = N3.frac (-9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E0AtanH1 = N3.frac (818576090985612535239210973722091104139749034361608501480918744721015189285573270859242701975680841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ec45fb0622ab2d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082E0AtanH2 = N3.frac (135303336718924120431307279330806140278833700775876586108483959709692146757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ab0abd0aec8babe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9309742921782924500889 : Int) * (135303336718924120431307279330806140278833700775876586108483959709692146757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1259639281312615494290794384395486660764068915234271649564091430179801713324446966532567164966973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH2) = N3.frac (-1259639281312615494290794384395486660764068915234271649564091430179801713324446966532567164966973) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1259639281312615494290794384395486660764068915234271649564091430179801713324446966532567164966973 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818576090985612535239210973722091104139749034361608501480918744721015189285573270859242701975680841 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH2)) = N3.frac (818576090985612535239210973722091104139749034361608501480918744721015189285573270859242701975680841) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818576090985612535239210973722091104139749034361608501480918744721015189285573270859242701975680841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818576090985612535239210973722091104139749034361608501480918744721015189285573270859242701975680841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH2)) = q11EdgeS004G023082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082E0AtanDown ^ 2) 1 4 q11EdgeS004G023082E0AtanH2 q11EdgeS004G023082E0AtanH1 q11EdgeS004G023082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ca63aaaf13414c3c : q11EdgeS004G023082E0AtanH0 = N3.frac (991625958740461793187439985637670619665634849492695528961380957819146719541832957923603645797614825361398753790289156693877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanH0_exact : hsum (-q11EdgeS004G023082E0AtanDown ^ 2) 0 6 = q11EdgeS004G023082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96487009083 : Int) * (-96487009083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E0AtanDown ^ 2) = (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) := pow_two q11EdgeS004G023082E0AtanDown
  have hBridge8 : (q11EdgeS004G023082E0AtanDown ^ 2) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E0AtanDown ^ 2)) = N3.frac (-9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E0AtanH0 = N3.frac (991625958740461793187439985637670619665634849492695528961380957819146719541832957923603645797614825361398753790289156693877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca63aaaf13414c3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082E0AtanH1 = N3.frac (818576090985612535239210973722091104139749034361608501480918744721015189285573270859242701975680841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ec45fb0622ab2d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9309742921782924500889 : Int) * (818576090985612535239210973722091104139749034361608501480918744721015189285573270859242701975680841 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2540244322998013830088895583488951951301880746555523478422894449002614934650902008809815215238239741423967419218628255883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH1) = N3.frac (-2540244322998013830088895583488951951301880746555523478422894449002614934650902008809815215238239741423967419218628255883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2540244322998013830088895583488951951301880746555523478422894449002614934650902008809815215238239741423967419218628255883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991625958740461793187439985637670619665634849492695528961380957819146719541832957923603645797614825361398753790289156693877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH1)) = N3.frac (991625958740461793187439985637670619665634849492695528961380957819146719541832957923603645797614825361398753790289156693877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991625958740461793187439985637670619665634849492695528961380957819146719541832957923603645797614825361398753790289156693877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991625958740461793187439985637670619665634849492695528961380957819146719541832957923603645797614825361398753790289156693877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082E0AtanDown ^ 2)) * q11EdgeS004G023082E0AtanH1)) = q11EdgeS004G023082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082E0AtanDown ^ 2) 0 5 q11EdgeS004G023082E0AtanH1 q11EdgeS004G023082E0AtanH0 q11EdgeS004G023082E0AtanH1_exact hBridge33
theorem q11EdgeS004G023082E0AtanP0_exact : (q11EdgeS004G023082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G023082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_428e9842501edfcf : q11EdgeS004G023082E0AtanP1 = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanP1_exact : (q11EdgeS004G023082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G023082E0AtanP1 = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_428e9842501edfcf
  have hBridge2 : q11EdgeS004G023082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96487009083 : Int) * (-96487009083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E0AtanDown ^ 2) = (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) := pow_two q11EdgeS004G023082E0AtanDown
  have hBridge10 : (q11EdgeS004G023082E0AtanDown ^ 2) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9309742921782924500889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E0AtanP0 * (q11EdgeS004G023082E0AtanDown ^ 2)) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9309742921782924500889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9309742921782924500889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082E0AtanP0 * (q11EdgeS004G023082E0AtanDown ^ 2)) = q11EdgeS004G023082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E0AtanDown ^ 2) 0 q11EdgeS004G023082E0AtanP0 q11EdgeS004G023082E0AtanP1 q11EdgeS004G023082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c6b865705b907b6b : q11EdgeS004G023082E0AtanP2 = N3.frac (86671313269687263901270622687630289761790321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanP2_exact : (q11EdgeS004G023082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G023082E0AtanP2 = N3.frac (86671313269687263901270622687630289761790321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6b865705b907b6b
  have hBridge2 : q11EdgeS004G023082E0AtanP1 = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_428e9842501edfcf
  have hBridge3 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96487009083 : Int) * (-96487009083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E0AtanDown ^ 2) = (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) := pow_two q11EdgeS004G023082E0AtanDown
  have hBridge10 : (q11EdgeS004G023082E0AtanDown ^ 2) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9309742921782924500889 : Int) * (9309742921782924500889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (86671313269687263901270622687630289761790321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E0AtanP1 * (q11EdgeS004G023082E0AtanDown ^ 2)) = N3.frac (86671313269687263901270622687630289761790321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86671313269687263901270622687630289761790321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (86671313269687263901270622687630289761790321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082E0AtanP1 * (q11EdgeS004G023082E0AtanDown ^ 2)) = q11EdgeS004G023082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E0AtanDown ^ 2) 1 q11EdgeS004G023082E0AtanP1 q11EdgeS004G023082E0AtanP2 q11EdgeS004G023082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_71323c0d2c329df3 : q11EdgeS004G023082E0AtanP3 = N3.frac (806887645234101463671777086214450413615637401581975774771996095369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanP3_exact : (q11EdgeS004G023082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G023082E0AtanP3 = N3.frac (806887645234101463671777086214450413615637401581975774771996095369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_71323c0d2c329df3
  have hBridge2 : q11EdgeS004G023082E0AtanP2 = N3.frac (86671313269687263901270622687630289761790321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6b865705b907b6b
  have hBridge3 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96487009083 : Int) * (-96487009083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E0AtanDown ^ 2) = (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) := pow_two q11EdgeS004G023082E0AtanDown
  have hBridge10 : (q11EdgeS004G023082E0AtanDown ^ 2) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86671313269687263901270622687630289761790321 : Int) * (9309742921782924500889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (806887645234101463671777086214450413615637401581975774771996095369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E0AtanP2 * (q11EdgeS004G023082E0AtanDown ^ 2)) = N3.frac (806887645234101463671777086214450413615637401581975774771996095369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (806887645234101463671777086214450413615637401581975774771996095369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (806887645234101463671777086214450413615637401581975774771996095369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082E0AtanP2 * (q11EdgeS004G023082E0AtanDown ^ 2)) = q11EdgeS004G023082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E0AtanDown ^ 2) 2 q11EdgeS004G023082E0AtanP2 q11EdgeS004G023082E0AtanP3 q11EdgeS004G023082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_75d56f3993a744bc : q11EdgeS004G023082E0AtanP4 = N3.frac (7511916543892267596132474783882596866603817626780095692896250280383042753590031169283041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanP4_exact : (q11EdgeS004G023082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G023082E0AtanP4 = N3.frac (7511916543892267596132474783882596866603817626780095692896250280383042753590031169283041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75d56f3993a744bc
  have hBridge2 : q11EdgeS004G023082E0AtanP3 = N3.frac (806887645234101463671777086214450413615637401581975774771996095369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_71323c0d2c329df3
  have hBridge3 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96487009083 : Int) * (-96487009083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E0AtanDown ^ 2) = (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) := pow_two q11EdgeS004G023082E0AtanDown
  have hBridge10 : (q11EdgeS004G023082E0AtanDown ^ 2) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (806887645234101463671777086214450413615637401581975774771996095369 : Int) * (9309742921782924500889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7511916543892267596132474783882596866603817626780095692896250280383042753590031169283041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E0AtanP3 * (q11EdgeS004G023082E0AtanDown ^ 2)) = N3.frac (7511916543892267596132474783882596866603817626780095692896250280383042753590031169283041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7511916543892267596132474783882596866603817626780095692896250280383042753590031169283041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7511916543892267596132474783882596866603817626780095692896250280383042753590031169283041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082E0AtanP3 * (q11EdgeS004G023082E0AtanDown ^ 2)) = q11EdgeS004G023082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E0AtanDown ^ 2) 3 q11EdgeS004G023082E0AtanP3 q11EdgeS004G023082E0AtanP4 q11EdgeS004G023082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3d4119eec8f48ee8 : q11EdgeS004G023082E0AtanP5 = N3.frac (69934011873525087550578669566550456720857332755850005128592242935760752817303660069995766961239638942897123449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanP5_exact : (q11EdgeS004G023082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G023082E0AtanP5 = N3.frac (69934011873525087550578669566550456720857332755850005128592242935760752817303660069995766961239638942897123449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d4119eec8f48ee8
  have hBridge2 : q11EdgeS004G023082E0AtanP4 = N3.frac (7511916543892267596132474783882596866603817626780095692896250280383042753590031169283041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75d56f3993a744bc
  have hBridge3 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96487009083 : Int) * (-96487009083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E0AtanDown ^ 2) = (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) := pow_two q11EdgeS004G023082E0AtanDown
  have hBridge10 : (q11EdgeS004G023082E0AtanDown ^ 2) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7511916543892267596132474783882596866603817626780095692896250280383042753590031169283041 : Int) * (9309742921782924500889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (69934011873525087550578669566550456720857332755850005128592242935760752817303660069995766961239638942897123449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E0AtanP4 * (q11EdgeS004G023082E0AtanDown ^ 2)) = N3.frac (69934011873525087550578669566550456720857332755850005128592242935760752817303660069995766961239638942897123449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69934011873525087550578669566550456720857332755850005128592242935760752817303660069995766961239638942897123449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (69934011873525087550578669566550456720857332755850005128592242935760752817303660069995766961239638942897123449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082E0AtanP4 * (q11EdgeS004G023082E0AtanDown ^ 2)) = q11EdgeS004G023082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E0AtanDown ^ 2) 4 q11EdgeS004G023082E0AtanP4 q11EdgeS004G023082E0AtanP5 q11EdgeS004G023082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_66003c697dffda1e : q11EdgeS004G023082E0AtanP6 = N3.frac (651067672031433182481150027414348085259839596972328229427774984526962098354201079133035824630420764685703718788681152476982143246161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanP6_exact : (q11EdgeS004G023082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G023082E0AtanP6 = N3.frac (651067672031433182481150027414348085259839596972328229427774984526962098354201079133035824630420764685703718788681152476982143246161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_66003c697dffda1e
  have hBridge2 : q11EdgeS004G023082E0AtanP5 = N3.frac (69934011873525087550578669566550456720857332755850005128592242935760752817303660069995766961239638942897123449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d4119eec8f48ee8
  have hBridge3 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96487009083 : Int) * (-96487009083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9309742921782924500889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E0AtanDown ^ 2) = (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanDown) := pow_two q11EdgeS004G023082E0AtanDown
  have hBridge10 : (q11EdgeS004G023082E0AtanDown ^ 2) = N3.frac (9309742921782924500889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69934011873525087550578669566550456720857332755850005128592242935760752817303660069995766961239638942897123449 : Int) * (9309742921782924500889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (651067672031433182481150027414348085259839596972328229427774984526962098354201079133035824630420764685703718788681152476982143246161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E0AtanP5 * (q11EdgeS004G023082E0AtanDown ^ 2)) = N3.frac (651067672031433182481150027414348085259839596972328229427774984526962098354201079133035824630420764685703718788681152476982143246161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (651067672031433182481150027414348085259839596972328229427774984526962098354201079133035824630420764685703718788681152476982143246161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (651067672031433182481150027414348085259839596972328229427774984526962098354201079133035824630420764685703718788681152476982143246161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082E0AtanP5 * (q11EdgeS004G023082E0AtanDown ^ 2)) = q11EdgeS004G023082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E0AtanDown ^ 2) 5 q11EdgeS004G023082E0AtanP5 q11EdgeS004G023082E0AtanP6 q11EdgeS004G023082E0AtanP5_exact hBridge19
def q11EdgeS004G023082E0AtanSeries : QI := ⟨((-1503694935141345957627947163659684464414870573232301490412428799124608766434510604106496761111856188079393754698296890401719696300921936648407900514987348939563 : Rat) / (5005 * 2 ^ 520)), ((-1503694935125673235062879215231544104213993787166945374561152310602815895476310728007843264308221447458941087933992893810183698179120408667450120366525218729173 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G023082E0AtanShifted : QI := ⟨((616205190267262732829755462285035761583101390368924289294870294248860544123724062071157696781052857850662015933922512653289772316636902294419656810290467297738174447974556357 : Rat) / (477313995361328125 * 2 ^ 520)), ((123241038053751480025848078551913333862118534620092560922509620418230694425506407585306698784236530106106703042303974397558716680678506344431486864442878560704460270030826559 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G023082E0AtanPositive : QI := ⟨((391456139245370673973551224289539965180757750133950251474996653507827464556375851361551211164649855482486115313203872144890821440648873553504152512859675753595204612905751489 : Rat) / (95462799072265625 * 2 ^ 520)), ((1957280696228348037175432711918490828660988040617600839571083222101653020421369169311792427788881768165897459249662295212228012217029216272959106260728382469876104607000747323 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G023082E0AtanValue : QI := ⟨((1313563359139 : Rat) / 1099511627776), ((1313563359141 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0ffe0424ab086956 : q11EdgeS004G023082E0AtanSeries.lo = N3.frac (-1503694935141345957627947163659684464414870573232301490412428799124608766434510604106496761111856188079393754698296890401719696300921936648407900514987348939563) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_092c6c88d8f550ca : q11EdgeS004G023082E0AtanSeries.hi = N3.frac (-1503694935125673235062879215231544104213993787166945374561152310602815895476310728007843264308221447458941087933992893810183698179120408667450120366525218729173) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanSeries_exact : atser q11EdgeS004G023082E0AtanRatio = q11EdgeS004G023082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082E0AtanRatio q11EdgeS004G023082E0AtanDown q11EdgeS004G023082E0AtanUp q11EdgeS004G023082E0AtanH0 q11EdgeS004G023082E0AtanP6 q11EdgeS004G023082E0AtanSeries
    q11EdgeS004G023082E0AtanDown_exact q11EdgeS004G023082E0AtanUp_exact q11EdgeS004G023082E0AtanH0_exact q11EdgeS004G023082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082E0AtanDown = N3.frac (-96487009083) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082E0AtanUp = N3.frac (-48243504541) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G023082E0AtanH0 = N3.frac (991625958740461793187439985637670619665634849492695528961380957819146719541832957923603645797614825361398753790289156693877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca63aaaf13414c3c
  have hBridge7 : q11EdgeS004G023082E0AtanP6 = N3.frac (651067672031433182481150027414348085259839596972328229427774984526962098354201079133035824630420764685703718788681152476982143246161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_66003c697dffda1e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-96487009083 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96487009082 rfl
  have hBridge11 : q11EdgeS004G023082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-96487009083 : Int) * (991625958740461793187439985637670619665634849492695528961380957819146719541832957923603645797614825361398753790289156693877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-95679022887929520278890989415739314626640348145963051445050254033319249399742490209643501792166376434380740314548510539118520349484791 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanH0) = N3.frac (-95679022887929520278890989415739314626640348145963051445050254033319249399742490209643501792166376434380740314548510539118520349484791) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G023082E0AtanDown) = N3.frac (96487009083) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-96487009083) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (96487009083 : Int) * (651067672031433182481150027414348085259839596972328229427774984526962098354201079133035824630420764685703718788681152476982143246161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (62819572384944558539566319171413902706989801608192093172455032824533176442298538873517629376479803440341300355010356116637484003821143511880363 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G023082E0AtanDown) * q11EdgeS004G023082E0AtanP6) = N3.frac (62819572384944558539566319171413902706989801608192093172455032824533176442298538873517629376479803440341300355010356116637484003821143511880363) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (62819572384944558539566319171413902706989801608192093172455032824533176442298538873517629376479803440341300355010356116637484003821143511880363 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (62819572384944558539566319171413902706989801608192093172455032824533176442298538873517629376479803440341300355010356116637484003821143511880363 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G023082E0AtanDown) * q11EdgeS004G023082E0AtanP6) / (13 : Rat)) = N3.frac (62819572384944558539566319171413902706989801608192093172455032824533176442298538873517629376479803440341300355010356116637484003821143511880363) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-95679022887929520278890989415739314626640348145963051445050254033319249399742490209643501792166376434380740314548510539118520349484791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (62819572384944558539566319171413902706989801608192093172455032824533176442298538873517629376479803440341300355010356116637484003821143511880363 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1503694935141345957627947163659684464414870573232301490412428799124608766434510604106496761111856188079393754698296890401719696300921936648407900514987348939563 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanH0) - (((-q11EdgeS004G023082E0AtanDown) * q11EdgeS004G023082E0AtanP6) / (13 : Rat))) = N3.frac (-1503694935141345957627947163659684464414870573232301490412428799124608766434510604106496761111856188079393754698296890401719696300921936648407900514987348939563) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-95679022887929520278890989415739314626640348145963051445050254033319249399742490209643501792166376434380740314548510539118520349484791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (62819572384944558539566319171413902706989801608192093172455032824533176442298538873517629376479803440341300355010356116637484003821143511880363 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1503694935141297586557210756349608998349108584527217108265190491212865976059235713560636191236923579504773865249647827600446338326712125785724958234483201060053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanH0) + (((-q11EdgeS004G023082E0AtanDown) * q11EdgeS004G023082E0AtanP6) / (13 : Rat))) = N3.frac (-1503694935141297586557210756349608998349108584527217108265190491212865976059235713560636191236923579504773865249647827600446338326712125785724958234483201060053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-48243504541 : Int) * 1099511627776 - (-96487009083 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G023082E0AtanUp - q11EdgeS004G023082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1503694935141297586557210756349608998349108584527217108265190491212865976059235713560636191236923579504773865249647827600446338326712125785724958234483201060053 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1503694935125673235062879215231544104213993787166945374561152310602815895476310728007843264308221447458941087933992893810183698179120408667450120366525218729173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanH0) + (((-q11EdgeS004G023082E0AtanDown) * q11EdgeS004G023082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G023082E0AtanUp - q11EdgeS004G023082E0AtanDown)) = N3.frac (-1503694935125673235062879215231544104213993787166945374561152310602815895476310728007843264308221447458941087933992893810183698179120408667450120366525218729173) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G023082E0AtanSeries.lo = N3.frac (-1503694935141345957627947163659684464414870573232301490412428799124608766434510604106496761111856188079393754698296890401719696300921936648407900514987348939563) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ffe0424ab086956
  have hBridge53 : q11EdgeS004G023082E0AtanSeries.hi = N3.frac (-1503694935125673235062879215231544104213993787166945374561152310602815895476310728007843264308221447458941087933992893810183698179120408667450120366525218729173) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_092c6c88d8f550ca
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1503694935141345957627947163659684464414870573232301490412428799124608766434510604106496761111856188079393754698296890401719696300921936648407900514987348939563 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1503694935141345957627947163659684464414870573232301490412428799124608766434510604106496761111856188079393754698296890401719696300921936648407900514987348939563 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanH0) - (((-q11EdgeS004G023082E0AtanDown) * q11EdgeS004G023082E0AtanP6) / (13 : Rat))) = q11EdgeS004G023082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1503694935125673235062879215231544104213993787166945374561152310602815895476310728007843264308221447458941087933992893810183698179120408667450120366525218729173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1503694935125673235062879215231544104213993787166945374561152310602815895476310728007843264308221447458941087933992893810183698179120408667450120366525218729173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G023082E0AtanDown * q11EdgeS004G023082E0AtanH0) + (((-q11EdgeS004G023082E0AtanDown) * q11EdgeS004G023082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G023082E0AtanUp - q11EdgeS004G023082E0AtanDown)) = q11EdgeS004G023082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_27ed6377818cb5ae : q11EdgeS004G023082E0AtanShifted.lo = N3.frac (616205190267262732829755462285035761583101390368924289294870294248860544123724062071157696781052857850662015933922512653289772316636902294419656810290467297738174447974556357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc5ab00f82df0722 : q11EdgeS004G023082E0AtanShifted.hi = N3.frac (123241038053751480025848078551913333862118534620092560922509620418230694425506407585306698784236530106106703042303974397558716680678506344431486864442878560704460270030826559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanShifted_exact : atanS q11EdgeS004G023082E0AtanReduced = q11EdgeS004G023082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082E0AtanReduced q11EdgeS004G023082E0AtanRatio q11EdgeS004G023082E0AtanIndex q11EdgeS004G023082E0AtanSeries q11EdgeS004G023082E0AtanShifted
    q11EdgeS004G023082E0AtanIndex_exact q11EdgeS004G023082E0AtanRatio_exact q11EdgeS004G023082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082E0AtanSeries.lo = N3.frac (-1503694935141345957627947163659684464414870573232301490412428799124608766434510604106496761111856188079393754698296890401719696300921936648407900514987348939563) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ffe0424ab086956
  have hBridge9 : q11EdgeS004G023082E0AtanSeries.hi = N3.frac (-1503694935125673235062879215231544104213993787166945374561152310602815895476310728007843264308221447458941087933992893810183698179120408667450120366525218729173) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_092c6c88d8f550ca
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1503694935141345957627947163659684464414870573232301490412428799124608766434510604106496761111856188079393754698296890401719696300921936648407900514987348939563 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (616205190267262732829755462285035761583101390368924289294870294248860544123724062071157696781052857850662015933922512653289772316636902294419656810290467297738174447974556357 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G023082E0AtanSeries.lo) = N3.frac (616205190267262732829755462285035761583101390368924289294870294248860544123724062071157696781052857850662015933922512653289772316636902294419656810290467297738174447974556357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1503694935125673235062879215231544104213993787166945374561152310602815895476310728007843264308221447458941087933992893810183698179120408667450120366525218729173 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (123241038053751480025848078551913333862118534620092560922509620418230694425506407585306698784236530106106703042303974397558716680678506344431486864442878560704460270030826559 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G023082E0AtanSeries.hi) = N3.frac (123241038053751480025848078551913333862118534620092560922509620418230694425506407585306698784236530106106703042303974397558716680678506344431486864442878560704460270030826559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082E0AtanShifted.lo = N3.frac (616205190267262732829755462285035761583101390368924289294870294248860544123724062071157696781052857850662015933922512653289772316636902294419656810290467297738174447974556357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27ed6377818cb5ae
  have hBridge21 : q11EdgeS004G023082E0AtanShifted.hi = N3.frac (123241038053751480025848078551913333862118534620092560922509620418230694425506407585306698784236530106106703042303974397558716680678506344431486864442878560704460270030826559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc5ab00f82df0722
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (616205190267262732829755462285035761583101390368924289294870294248860544123724062071157696781052857850662015933922512653289772316636902294419656810290467297738174447974556357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (616205190267262732829755462285035761583101390368924289294870294248860544123724062071157696781052857850662015933922512653289772316636902294419656810290467297738174447974556357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G023082E0AtanSeries.lo) = q11EdgeS004G023082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (123241038053751480025848078551913333862118534620092560922509620418230694425506407585306698784236530106106703042303974397558716680678506344431486864442878560704460270030826559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (123241038053751480025848078551913333862118534620092560922509620418230694425506407585306698784236530106106703042303974397558716680678506344431486864442878560704460270030826559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G023082E0AtanSeries.hi) = q11EdgeS004G023082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_87894fe3b62b9932 : q11EdgeS004G023082E0AtanPositive.lo = N3.frac (391456139245370673973551224289539965180757750133950251474996653507827464556375851361551211164649855482486115313203872144890821440648873553504152512859675753595204612905751489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f6e208d37d34983 : q11EdgeS004G023082E0AtanPositive.hi = N3.frac (1957280696228348037175432711918490828660988040617600839571083222101653020421369169311792427788881768165897459249662295212228012217029216272959106260728382469876104607000747323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E0AtanPositive_exact : atanP q11EdgeS004G023082E0AtanMagnitude = q11EdgeS004G023082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082E0AtanMagnitude q11EdgeS004G023082E0AtanReduced q11EdgeS004G023082E0AtanShifted q11EdgeS004G023082E0AtanPositive
    q11EdgeS004G023082E0AtanReduced_exact q11EdgeS004G023082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082E0AtanMagnitude = N3.frac (15831612335796858383) (6252183762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6252183762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6252183762499999999 rfl
  have hInt7 : (1 : Int) * 6252183762500000000 < (15831612335796858383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9579428573296858382 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082E0AtanShifted.lo = N3.frac (616205190267262732829755462285035761583101390368924289294870294248860544123724062071157696781052857850662015933922512653289772316636902294419656810290467297738174447974556357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27ed6377818cb5ae
  have hBridge24 : q11EdgeS004G023082E0AtanShifted.hi = N3.frac (123241038053751480025848078551913333862118534620092560922509620418230694425506407585306698784236530106106703042303974397558716680678506344431486864442878560704460270030826559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc5ab00f82df0722
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (123241038053751480025848078551913333862118534620092560922509620418230694425506407585306698784236530106106703042303974397558716680678506344431486864442878560704460270030826559 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (391456139245370673973551224289539965180757750133950251474996653507827464556375851361551211164649855482486115313203872144890821440648873553504152512859675753595204612905751489 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082E0AtanShifted.hi) = N3.frac (391456139245370673973551224289539965180757750133950251474996653507827464556375851361551211164649855482486115313203872144890821440648873553504152512859675753595204612905751489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (616205190267262732829755462285035761583101390368924289294870294248860544123724062071157696781052857850662015933922512653289772316636902294419656810290467297738174447974556357 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1957280696228348037175432711918490828660988040617600839571083222101653020421369169311792427788881768165897459249662295212228012217029216272959106260728382469876104607000747323 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082E0AtanShifted.lo) = N3.frac (1957280696228348037175432711918490828660988040617600839571083222101653020421369169311792427788881768165897459249662295212228012217029216272959106260728382469876104607000747323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082E0AtanPositive.lo = N3.frac (391456139245370673973551224289539965180757750133950251474996653507827464556375851361551211164649855482486115313203872144890821440648873553504152512859675753595204612905751489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87894fe3b62b9932
  have hBridge46 : q11EdgeS004G023082E0AtanPositive.hi = N3.frac (1957280696228348037175432711918490828660988040617600839571083222101653020421369169311792427788881768165897459249662295212228012217029216272959106260728382469876104607000747323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f6e208d37d34983
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (391456139245370673973551224289539965180757750133950251474996653507827464556375851361551211164649855482486115313203872144890821440648873553504152512859675753595204612905751489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (391456139245370673973551224289539965180757750133950251474996653507827464556375851361551211164649855482486115313203872144890821440648873553504152512859675753595204612905751489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082E0AtanShifted.hi) = q11EdgeS004G023082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1957280696228348037175432711918490828660988040617600839571083222101653020421369169311792427788881768165897459249662295212228012217029216272959106260728382469876104607000747323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1957280696228348037175432711918490828660988040617600839571083222101653020421369169311792427788881768165897459249662295212228012217029216272959106260728382469876104607000747323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082E0AtanShifted.lo) = q11EdgeS004G023082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082E0AtanValue_exact : atanI q11EdgeS004G023082E0AtanArgument = q11EdgeS004G023082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082E0AtanArgument q11EdgeS004G023082E0AtanMagnitude q11EdgeS004G023082E0AtanPositive q11EdgeS004G023082E0AtanValue
    q11EdgeS004G023082E0AtanMagnitude_exact q11EdgeS004G023082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082E0AtanArgument = N3.frac (15831612335796858383) (6252183762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6252183762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6252183762499999999 rfl
  have hInt7 : (0 : Int) * 6252183762500000000 ≤ (15831612335796858383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15831612335796858383 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082E0AtanPositive.lo = N3.frac (391456139245370673973551224289539965180757750133950251474996653507827464556375851361551211164649855482486115313203872144890821440648873553504152512859675753595204612905751489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87894fe3b62b9932
  have hBridge10 : q11EdgeS004G023082E0AtanPositive.hi = N3.frac (1957280696228348037175432711918490828660988040617600839571083222101653020421369169311792427788881768165897459249662295212228012217029216272959106260728382469876104607000747323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f6e208d37d34983
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1313563359139 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (391456139245370673973551224289539965180757750133950251474996653507827464556375851361551211164649855482486115313203872144890821440648873553504152512859675753595204612905751489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106881838649186294581052215658197446613806838656677894560967398860444215410755449314671396361892133797831179443124991129743100350988156019421441955405781723786796942925758464 rfl
  have hInt13 : (391456139245370673973551224289539965180757750133950251474996653507827464556375851361551211164649855482486115313203872144890821440648873553504152512859675753595204612905751489 : Int) * 1099511627776 < ((1313563359139 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 220784561201217506607268072994245228523079030152232890866310067085978777609352473629143939879930872332972577638043771978279547029254971825216743656290755876213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G023082E0AtanPositive.lo) = N3.frac (1313563359139) 1099511627776 := root129_rdn_cert (1313563359139 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1313563359141 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1957280696228348037175432711918490828660988040617600839571083222101653020421369169311792427788881768165897459249662295212228012217029216272959106260728382469876104607000747323 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 539481278440971876072805258892269250776093120474205425499722329717900627598085142096272938337986533135807260023396212471188763713799206941018452040410741489444454360204443647 rfl
  have hInt17 : (1957280696228348037175432711918490828660988040617600839571083222101653020421369169311792427788881768165897459249662295212228012217029216272959106260728382469876104607000747323 : Int) * 1099511627776 ≤ (1313563359141 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1098850720811047129868796184369944124908336223570348501636665000014214337502454472622803742871128497518211525382447603068924473187416432282172476018071946510555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G023082E0AtanPositive.hi) = N3.frac (1313563359141) 1099511627776 := root129_rup_cert (1313563359141 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082E0AtanValue.lo = N3.frac (1313563359139) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G023082E0AtanValue.hi = N3.frac (1313563359141) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1313563359139 : Int) * 1099511627776 = (1313563359139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082E0AtanPositive.lo) = q11EdgeS004G023082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1313563359141 : Int) * 1099511627776 = (1313563359141 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082E0AtanPositive.hi) = q11EdgeS004G023082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082E0 : EV := ⟨⟨((573513409439 : Rat) / 1099511627776), ((573513409443 : Rat) / 1099511627776)⟩, ⟨((1724475820907 : Rat) / 2199023255552), ((431118955227 : Rat) / 549755813888)⟩, ⟨((1313563359139 : Rat) / 1099511627776), ((1313563359141 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G023082E0AtU_exact : edge q11EdgeS004G023082E0U q11EdgeS004G023082Y = q11EdgeS004G023082E0 := by
  refine q11Edge082_exact q11EdgeS004G023082E0U q11EdgeS004G023082Y q11EdgeS004G023082E0LogArgument q11EdgeS004G023082E0AtanArgument q11EdgeS004G023082E0LogValue q11EdgeS004G023082E0AtanValue q11EdgeS004G023082E0
    q11EdgeS004G023082E0LogArgument_exact q11EdgeS004G023082E0AtanArgument_exact q11EdgeS004G023082E0LogValue_exact q11EdgeS004G023082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082E0U = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge5 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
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
  have hInt17 : 0 < (365191213166096245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365191213166096244999 rfl
  have hInt18 : (0 : Int) * 365191213166096245000 ≤ (744085779782452344001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 744085779782452344001 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082E0LogValue.lo = N3.frac (1724475820907) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G023082E0LogValue.hi = N3.frac (431118955227) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1724475820907 : Int) * (2199023255552 : Int) = (1724475820907 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.lo) = N3.frac (1724475820907) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (431118955227 : Int) * (549755813888 : Int) = (431118955227 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.hi) = N3.frac (431118955227) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082E0AtanValue.lo = N3.frac (1313563359139) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G023082E0AtanValue.hi = N3.frac (1313563359141) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1724475820907 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-474547434645 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.lo) - (1 : Rat)) = N3.frac (-474547434645) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (160612794095098673998172520448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (744085779782452344001 : Int) * (-474547434645 : Int) * (160612794095098673998172520448000 : Int) = (-70620799590317433206528321062929 : Int) * 365191213166096245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.lo) - (1 : Rat))) = N3.frac (-70620799590317433206528321062929) (160612794095098673998172520448000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (1313563359139 : Int) * (2509574907735916781221445632 : Int) = (2412462854600744710518203125 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082E0AtanValue.lo) = N3.frac (2412462854600744710518203125) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (160612794095098673998172520448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (160612794095098673998172520448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-70620799590317433206528321062929 : Int) * 2509574907735916781221445632 + (2412462854600744710518203125 : Int) * 160612794095098673998172520448000) * (160612794095098673998172520448000 : Int) = (83776823104130228266636678937071 : Int) * 160612794095098673998172520448000 * 2509574907735916781221445632 := rfl
  have hBridge57 : ((q11EdgeS004G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082E0AtanValue.lo)) = N3.frac (83776823104130228266636678937071) (160612794095098673998172520448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((431118955227 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-118636858661 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.hi) - (1 : Rat)) = N3.frac (-118636858661) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (744085779782452344001 : Int) * (-118636858661 : Int) * (200765992618873342497715650560000 : Int) = (-88275999487710770063214788242661 : Int) * 365191213166096245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.hi) - (1 : Rat))) = N3.frac (-88275999487710770063214788242661) (200765992618873342497715650560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (1313563359141 : Int) * (2509574907735916781221445632 : Int) = (2412462854604417868478671875 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082E0AtanValue.hi) = N3.frac (2412462854604417868478671875) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-88275999487710770063214788242661 : Int) * 2509574907735916781221445632 + (2412462854604417868478671875 : Int) * 200765992618873342497715650560000) * (200765992618873342497715650560000 : Int) = (104721028880642659415078961757339 : Int) * 200765992618873342497715650560000 * 2509574907735916781221445632 := rfl
  have hBridge77 : ((q11EdgeS004G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082E0AtanValue.hi)) = N3.frac (104721028880642659415078961757339) (200765992618873342497715650560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (160612794095098673998172520448000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (573513409439 : Int) * 160612794095098673998172520448000 ≤ (83776823104130228266636678937071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120105106316241953433204971012096 rfl
  have hInt80 : (83776823104130228266636678937071 : Int) * 1099511627776 < ((573513409439 : Int)+1) * 160612794095098673998172520448000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40507687778856720564967549435903 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082E0AtanValue.lo))) = N3.frac (573513409439) 1099511627776 := root129_rdn_cert (573513409439 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (200765992618873342497715650560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((573513409443 : Int)-1) * 200765992618873342497715650560000 < (104721028880642659415078961757339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75460537827546432075180816728063 rfl
  have hInt84 : (104721028880642659415078961757339 : Int) * 1099511627776 ≤ (573513409443 : Int) * 200765992618873342497715650560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125305454791326910422534833831936 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082E0AtanValue.hi))) = N3.frac (573513409443) 1099511627776 := root129_rup_cert (573513409443 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082E0.g.lo = N3.frac (573513409439) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (573513409439 : Int) * 1099511627776 = (573513409439 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082E0AtanValue.lo))) = q11EdgeS004G023082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082E0.g.hi = N3.frac (573513409443) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (573513409443 : Int) * 1099511627776 = (573513409443 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082E0AtanValue.hi))) = q11EdgeS004G023082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082E0.l.lo = N3.frac (1724475820907) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1724475820907 : Int) * 2199023255552 = (1724475820907 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.lo) = q11EdgeS004G023082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082E0.l.hi = N3.frac (431118955227) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (431118955227 : Int) * 549755813888 = (431118955227 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E0LogValue.hi) = q11EdgeS004G023082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082E0.a.lo = N3.frac (1313563359139) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1313563359139 : Int) * 1099511627776 = (1313563359139 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G023082E0AtanValue.lo = q11EdgeS004G023082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082E0.a.hi = N3.frac (1313563359141) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1313563359141 : Int) * 1099511627776 = (1313563359141 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G023082E0AtanValue.hi = q11EdgeS004G023082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082E0_exact : edge (q11EdgeS004G023082X) q11EdgeS004G023082Y = q11EdgeS004G023082E0 := by
  rw [q11EdgeS004G023082E0U_exact]
  exact q11EdgeS004G023082E0AtU_exact

end Li2Lean.P0.Q11Data
end
