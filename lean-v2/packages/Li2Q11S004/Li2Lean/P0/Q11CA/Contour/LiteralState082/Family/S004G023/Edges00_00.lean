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
def q11EdgeS004G023082P00U : Rat := ((652787976490928282751 : Rat) / 365191213166096245000)
def q11EdgeS004G023082P00LogArgument : Rat := ((512481514427472398358778832756845804128001 : Rat) / 133364622173725147400178332603100025000000)
def q11EdgeS004G023082P00AtanArgument : Rat := ((652787976490928282751 : Rat) / 293852636837500000000)
theorem q11EdgeS004G023082P00U_exact : q11EdgeS004G023082X - pinnedEdge 0 = q11EdgeS004G023082P00U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 32 - (8 : Int) * 365191213166096245000) * (365191213166096245000 : Int) = (652787976490928282751 : Int) * 365191213166096245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G023082X - pinnedEdge 0) = N3.frac (652787976490928282751) (365191213166096245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082P00U = N3.frac (652787976490928282751) (365191213166096245000) := rfl
  have hInt9 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (652787976490928282751 : Int) * 365191213166096245000 = (652787976490928282751 : Int) * 365191213166096245000 := rfl
  have hBridge12 : (q11EdgeS004G023082X - pinnedEdge 0) = q11EdgeS004G023082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082P00LogArgument_exact : q11EdgeS004G023082P00U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082P00LogArgument := by
  have hBridge1 : q11EdgeS004G023082P00U = N3.frac (652787976490928282751) (365191213166096245000) := rfl
  have hInt2 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (652787976490928282751 : Int) * (652787976490928282751 : Int) * (133364622173725147400178332603100025000000 : Int) = (426132142251120736357372582756845804128001 : Int) * 365191213166096245000 * 365191213166096245000 := rfl
  have hBridge6 : (q11EdgeS004G023082P00U * q11EdgeS004G023082P00U) = N3.frac (426132142251120736357372582756845804128001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00U ^ 2) = (q11EdgeS004G023082P00U * q11EdgeS004G023082P00U) := pow_two q11EdgeS004G023082P00U
  have hBridge8 : (q11EdgeS004G023082P00U ^ 2) = N3.frac (426132142251120736357372582756845804128001) (133364622173725147400178332603100025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((426132142251120736357372582756845804128001 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 133364622173725147400178332603100025000000) * (133364622173725147400178332603100025000000 : Int) = (512481514427472398358778832756845804128001 : Int) * 133364622173725147400178332603100025000000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082P00U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (512481514427472398358778832756845804128001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082P00LogArgument = N3.frac (512481514427472398358778832756845804128001) (133364622173725147400178332603100025000000) := rfl
  have hInt23 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (512481514427472398358778832756845804128001 : Int) * 133364622173725147400178332603100025000000 = (512481514427472398358778832756845804128001 : Int) * 133364622173725147400178332603100025000000 := rfl
  have hBridge26 : ((q11EdgeS004G023082P00U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082P00AtanArgument_exact : q11EdgeS004G023082P00U / q11EdgeS004G023082Y = q11EdgeS004G023082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G023082P00U = N3.frac (652787976490928282751) (365191213166096245000) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (652787976490928282751 : Int) * 73038242633219249 * (293852636837500000000 : Int) = (652787976490928282751 : Int) * 365191213166096245000 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082P00U / q11EdgeS004G023082Y) = N3.frac (652787976490928282751) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082P00AtanArgument = N3.frac (652787976490928282751) (293852636837500000000) := rfl
  have hInt10 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (652787976490928282751 : Int) * 293852636837500000000 = (652787976490928282751 : Int) * 293852636837500000000 := rfl
  have hBridge13 : (q11EdgeS004G023082P00U / q11EdgeS004G023082Y) = q11EdgeS004G023082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082P00LogK : Int := 2
def q11EdgeS004G023082P00LogDown : Rat := ((132034496609 : Rat) / 137438953472)
def q11EdgeS004G023082P00LogUp : Rat := ((1056275972873 : Rat) / 1099511627776)
def q11EdgeS004G023082P00LogY : Rat := ((-5404456863 : Rat) / 269473450081)
theorem q11EdgeS004G023082P00LogK_exact : logRed q11EdgeS004G023082P00LogArgument = q11EdgeS004G023082P00LogK := by
  have hBridge1 : q11EdgeS004G023082P00LogArgument = N3.frac (512481514427472398358778832756845804128001) (133364622173725147400178332603100025000000) := rfl
  have hInt2 : (133364622173725147400178332603100025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1200781480432153382168193449154254872001 : Int) * 512481514427472398358778832756845804128001 + (-4614254526861855695867364508174882400467 : Int) * 133364622173725147400178332603100025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082P00LogArgument.num = (512481514427472398358778832756845804128001 : Int) ∧ q11EdgeS004G023082P00LogArgument.den = (133364622173725147400178332603100025000000 : Nat) := N3.canonical hInt2 (1200781480432153382168193449154254872001) (-4614254526861855695867364508174882400467) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 512481514427472398358778832756845804128001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (512481514427472398358778832756845804128001 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 512481514427472398358778832756845804128001 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (512481514427472398358778832756845804128001 : Int) * 1 * (533458488694900589600713330412400100000000 : Int) = (512481514427472398358778832756845804128001 : Int) * 133364622173725147400178332603100025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082P00LogArgument / pow2z (2 : Int)) = N3.frac (512481514427472398358778832756845804128001) (533458488694900589600713330412400100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (512481514427472398358778832756845804128001 : Int) * 3 ≤ (4 : Int) * 533458488694900589600713330412400100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596389411497185163326516823379062987615997 rfl
  have hBridge42 : (q11EdgeS004G023082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (533458488694900589600713330412400100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533458488694900589600713330412400099999999 rfl
  have hInt45 : (2 : Int) * 533458488694900589600713330412400100000000 ≤ (512481514427472398358778832756845804128001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 470527565892616015874909837445737212384003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G023082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 512481514427472398358778832756845804128001 : Int) - (Nat.log2 133364622173725147400178332603100025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G023082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G023082P00LogDown_exact : rdn (q11EdgeS004G023082P00LogArgument / pow2z q11EdgeS004G023082P00LogK) = q11EdgeS004G023082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G023082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P00LogArgument = N3.frac (512481514427472398358778832756845804128001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (533458488694900589600713330412400100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (512481514427472398358778832756845804128001 : Int) * 1 * (533458488694900589600713330412400100000000 : Int) = (512481514427472398358778832756845804128001 : Int) * 133364622173725147400178332603100025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P00LogArgument / pow2z q11EdgeS004G023082P00LogK) = N3.frac (512481514427472398358778832756845804128001) (533458488694900589600713330412400100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (533458488694900589600713330412400100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1056275972872 : Int) * 533458488694900589600713330412400100000000 ≤ (512481514427472398358778832756845804128001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226871546951746157515699104203952570955776 rfl
  have hInt18 : (512481514427472398358778832756845804128001 : Int) * 1099511627776 < ((1056275972872 : Int)+1) * 533458488694900589600713330412400100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306586941743154432085014226208447529044223 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082P00LogArgument / pow2z q11EdgeS004G023082P00LogK)) = N3.frac (1056275972872) 1099511627776 := root129_rdn_cert (1056275972872 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P00LogDown = N3.frac (132034496609) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1056275972872 : Int) * 137438953472 = (132034496609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082P00LogArgument / pow2z q11EdgeS004G023082P00LogK)) = q11EdgeS004G023082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P00LogUp_exact : rup (q11EdgeS004G023082P00LogArgument / pow2z q11EdgeS004G023082P00LogK) = q11EdgeS004G023082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G023082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P00LogArgument = N3.frac (512481514427472398358778832756845804128001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (533458488694900589600713330412400100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (512481514427472398358778832756845804128001 : Int) * 1 * (533458488694900589600713330412400100000000 : Int) = (512481514427472398358778832756845804128001 : Int) * 133364622173725147400178332603100025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P00LogArgument / pow2z q11EdgeS004G023082P00LogK) = N3.frac (512481514427472398358778832756845804128001) (533458488694900589600713330412400100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (533458488694900589600713330412400100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1056275972873 : Int)-1) * 533458488694900589600713330412400100000000 < (512481514427472398358778832756845804128001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226871546951746157515699104203952570955775 rfl
  have hInt18 : (512481514427472398358778832756845804128001 : Int) * 1099511627776 ≤ (1056275972873 : Int) * 533458488694900589600713330412400100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306586941743154432085014226208447529044224 rfl
  have hBridge19 : (rup (q11EdgeS004G023082P00LogArgument / pow2z q11EdgeS004G023082P00LogK)) = N3.frac (1056275972873) 1099511627776 := root129_rup_cert (1056275972873 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P00LogUp = N3.frac (1056275972873) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1056275972873 : Int) * 1099511627776 = (1056275972873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082P00LogArgument / pow2z q11EdgeS004G023082P00LogK)) = q11EdgeS004G023082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P00LogY_exact : logCoordinate q11EdgeS004G023082P00LogDown = q11EdgeS004G023082P00LogY := by
  have hBridge1 : q11EdgeS004G023082P00LogDown = N3.frac (132034496609) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((132034496609 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-5404456863 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082P00LogDown - (1 : Rat)) = N3.frac (-5404456863) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((132034496609 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (269473450081 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082P00LogDown + (1 : Rat)) = N3.frac (269473450081) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-5404456863 : Int) * 137438953472 * (269473450081 : Int) = (-5404456863 : Int) * 137438953472 * (269473450081 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082P00LogDown - (1 : Rat)) / (q11EdgeS004G023082P00LogDown + (1 : Rat))) = N3.frac (-5404456863) (269473450081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082P00LogDown = ((q11EdgeS004G023082P00LogDown - (1 : Rat)) / (q11EdgeS004G023082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082P00LogDown = N3.frac (-5404456863) (269473450081) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt23 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-5404456863 : Int) * 269473450081 = (-5404456863 : Int) * 269473450081 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082P00LogDown = q11EdgeS004G023082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082P00LogH0 : Rat := ((777461326534561465892623436370517351394074098499721815188184741431161484546720714059401126392794137682260315564879372 : Rat) / 777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385)
def q11EdgeS004G023082P00LogH1 : Rat := ((10707631575189367995710945193009103499145110505594152506012355681864798601780803634689907147169 : Rat) / 32115141935277918453990847058422232198005660235485318057400453844274305500360429020205681876355)
def q11EdgeS004G023082P00LogH2 : Rat := ((29492488427204541165624029935255184793694999151778050549850552773590112 : Rat) / 147420074266696564358571429832003183842296858194809254529580512341045185)
def q11EdgeS004G023082P00LogH3 : Rat := ((58021974753091117038112614899889885287544119735 : Rat) / 406026758479158999788005352538110815598681197517)
def q11EdgeS004G023082P00LogH4 : Rat := ((799038216669985438179092 : Rat) / 7188978089557162691749539)
def q11EdgeS004G023082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P00LogP1 : Rat := ((29208153984027800769 : Rat) / 72615940298557198906561)
def q11EdgeS004G023082P00LogP2 : Rat := ((853116259154679090539652000274756991361 : Rat) / 5273074785443623373870199383611828774008846721)
def q11EdgeS004G023082P00LogP3 : Rat := ((24917951063667633838638136650463935462452672187871962156609 : Rat) / 382909283809601465866419298264943334655316514791712349427481850236481)
def q11EdgeS004G023082P00LogP4 : Rat := ((727807351634073575157346032322709174137565881188261002859384148301748628632321 : Rat) / 27805317692881314678779954163136131773165073796956985331082644021016714718926778372472451841)
def q11EdgeS004G023082P00LogP5 : Rat := ((21257909197235488608440440592845084253957164827895755507984352792658368119742861743237537942054849 : Rat) / 2019109289568685738929090894742034246696041029777191410077778346689766579104520106673827644896300221965899931428801)
def q11EdgeS004G023082P00LogP6 : Rat := ((620904285211334964607821590186028853686214540873377886052498372485503991395209256469318614539303183070324218242378881 : Rat) / 146619519627581923276773708085040084726815161797682821065045831454854175686549186679932619734902977161772729888389888289343170795623263361)
theorem q11EdgeS004G023082P00LogH6_exact : hsum (q11EdgeS004G023082P00LogY ^ 2) 6 0 = q11EdgeS004G023082P00LogH6 := by
  have hBridge1 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt2 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge6 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge8 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082P00LogH5_exact : hsum (q11EdgeS004G023082P00LogY ^ 2) 5 1 = q11EdgeS004G023082P00LogH5 := by
  have hBridge1 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt2 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge6 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge8 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29208153984027800769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 72615940298557198906561 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH6)) = q11EdgeS004G023082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P00LogY ^ 2) 5 0 q11EdgeS004G023082P00LogH6 q11EdgeS004G023082P00LogH5 q11EdgeS004G023082P00LogH6_exact hBridge32
theorem q11EdgeS004G023082P00LogH4_exact : hsum (q11EdgeS004G023082P00LogY ^ 2) 4 2 = q11EdgeS004G023082P00LogH4 := by
  have hBridge1 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt2 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge6 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge8 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P00LogH4 = N3.frac (799038216669985438179092) (7188978089557162691749539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (798775343284129187972171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29208153984027800769 : Int) * (1 : Int) * (798775343284129187972171 : Int) = (29208153984027800769 : Int) * 72615940298557198906561 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH5) = N3.frac (29208153984027800769) (798775343284129187972171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (798775343284129187972171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7188978089557162691749539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 798775343284129187972171 + (29208153984027800769 : Int) * 9) * (7188978089557162691749539 : Int) = (799038216669985438179092 : Int) * 9 * 798775343284129187972171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH5)) = N3.frac (799038216669985438179092) (7188978089557162691749539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7188978089557162691749539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7188978089557162691749539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (799038216669985438179092 : Int) * 7188978089557162691749539 = (799038216669985438179092 : Int) * 7188978089557162691749539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH5)) = q11EdgeS004G023082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P00LogY ^ 2) 4 1 q11EdgeS004G023082P00LogH5 q11EdgeS004G023082P00LogH4 q11EdgeS004G023082P00LogH5_exact hBridge32
theorem q11EdgeS004G023082P00LogH3_exact : hsum (q11EdgeS004G023082P00LogY ^ 2) 3 3 = q11EdgeS004G023082P00LogH3 := by
  have hBridge1 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt2 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge6 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge8 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P00LogH3 = N3.frac (58021974753091117038112614899889885287544119735) (406026758479158999788005352538110815598681197517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P00LogH4 = N3.frac (799038216669985438179092) (7188978089557162691749539) := rfl
  have hInt19 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7188978089557162691749539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58003822639879857112572193219730116514097313931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29208153984027800769 : Int) * (799038216669985438179092 : Int) * (58003822639879857112572193219730116514097313931 : Int) = (2593159030179989362917382879966967635257972 : Int) * 72615940298557198906561 * 7188978089557162691749539 := rfl
  have hBridge23 : ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH4) = N3.frac (2593159030179989362917382879966967635257972) (58003822639879857112572193219730116514097313931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58003822639879857112572193219730116514097313931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (406026758479158999788005352538110815598681197517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58003822639879857112572193219730116514097313931 + (2593159030179989362917382879966967635257972 : Int) * 7) * (406026758479158999788005352538110815598681197517 : Int) = (58021974753091117038112614899889885287544119735 : Int) * 7 * 58003822639879857112572193219730116514097313931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH4)) = N3.frac (58021974753091117038112614899889885287544119735) (406026758479158999788005352538110815598681197517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (406026758479158999788005352538110815598681197517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (406026758479158999788005352538110815598681197517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58021974753091117038112614899889885287544119735 : Int) * 406026758479158999788005352538110815598681197517 = (58021974753091117038112614899889885287544119735 : Int) * 406026758479158999788005352538110815598681197517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH4)) = q11EdgeS004G023082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P00LogY ^ 2) 3 2 q11EdgeS004G023082P00LogH4 q11EdgeS004G023082P00LogH3 q11EdgeS004G023082P00LogH4_exact hBridge32
theorem q11EdgeS004G023082P00LogH2_exact : hsum (q11EdgeS004G023082P00LogY ^ 2) 2 4 = q11EdgeS004G023082P00LogH2 := by
  have hBridge1 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt2 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge6 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge8 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P00LogH2 = N3.frac (29492488427204541165624029935255184793694999151778050549850552773590112) (147420074266696564358571429832003183842296858194809254529580512341045185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P00LogH3 = N3.frac (58021974753091117038112614899889885287544119735) (406026758479158999788005352538110815598681197517) := rfl
  have hInt19 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (406026758479158999788005352538110815598681197517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29484014853339312871714285966400636768459371638961850905916102468209037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29208153984027800769 : Int) * (58021974753091117038112614899889885287544119735 : Int) * (29484014853339312871714285966400636768459371638961850905916102468209037 : Int) = (1694714773045658781948793770909605047125502563239928786890061076215 : Int) * 72615940298557198906561 * 406026758479158999788005352538110815598681197517 := rfl
  have hBridge23 : ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH3) = N3.frac (1694714773045658781948793770909605047125502563239928786890061076215) (29484014853339312871714285966400636768459371638961850905916102468209037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29484014853339312871714285966400636768459371638961850905916102468209037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147420074266696564358571429832003183842296858194809254529580512341045185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29484014853339312871714285966400636768459371638961850905916102468209037 + (1694714773045658781948793770909605047125502563239928786890061076215 : Int) * 5) * (147420074266696564358571429832003183842296858194809254529580512341045185 : Int) = (29492488427204541165624029935255184793694999151778050549850552773590112 : Int) * 5 * 29484014853339312871714285966400636768459371638961850905916102468209037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH3)) = N3.frac (29492488427204541165624029935255184793694999151778050549850552773590112) (147420074266696564358571429832003183842296858194809254529580512341045185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147420074266696564358571429832003183842296858194809254529580512341045185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147420074266696564358571429832003183842296858194809254529580512341045185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29492488427204541165624029935255184793694999151778050549850552773590112 : Int) * 147420074266696564358571429832003183842296858194809254529580512341045185 = (29492488427204541165624029935255184793694999151778050549850552773590112 : Int) * 147420074266696564358571429832003183842296858194809254529580512341045185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH3)) = q11EdgeS004G023082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P00LogY ^ 2) 2 3 q11EdgeS004G023082P00LogH3 q11EdgeS004G023082P00LogH2 q11EdgeS004G023082P00LogH3_exact hBridge32
theorem q11EdgeS004G023082P00LogH1_exact : hsum (q11EdgeS004G023082P00LogY ^ 2) 1 5 = q11EdgeS004G023082P00LogH1 := by
  have hBridge1 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt2 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge6 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge8 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P00LogH1 = N3.frac (10707631575189367995710945193009103499145110505594152506012355681864798601780803634689907147169) (32115141935277918453990847058422232198005660235485318057400453844274305500360429020205681876355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P00LogH2 = N3.frac (29492488427204541165624029935255184793694999151778050549850552773590112) (147420074266696564358571429832003183842296858194809254529580512341045185) := rfl
  have hInt19 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147420074266696564358571429832003183842296858194809254529580512341045185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10705047311759306151330282352807410732668553411828439352466817948091435166786809673401893958785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29208153984027800769 : Int) * (29492488427204541165624029935255184793694999151778050549850552773590112 : Int) * (10705047311759306151330282352807410732668553411828439352466817948091435166786809673401893958785 : Int) = (861421143353948126887613400564255492185697921904384515179244591121144997997987096004396128 : Int) * 72615940298557198906561 * 147420074266696564358571429832003183842296858194809254529580512341045185 := rfl
  have hBridge23 : ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH2) = N3.frac (861421143353948126887613400564255492185697921904384515179244591121144997997987096004396128) (10705047311759306151330282352807410732668553411828439352466817948091435166786809673401893958785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10705047311759306151330282352807410732668553411828439352466817948091435166786809673401893958785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32115141935277918453990847058422232198005660235485318057400453844274305500360429020205681876355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10705047311759306151330282352807410732668553411828439352466817948091435166786809673401893958785 + (861421143353948126887613400564255492185697921904384515179244591121144997997987096004396128 : Int) * 3) * (32115141935277918453990847058422232198005660235485318057400453844274305500360429020205681876355 : Int) = (10707631575189367995710945193009103499145110505594152506012355681864798601780803634689907147169 : Int) * 3 * 10705047311759306151330282352807410732668553411828439352466817948091435166786809673401893958785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH2)) = N3.frac (10707631575189367995710945193009103499145110505594152506012355681864798601780803634689907147169) (32115141935277918453990847058422232198005660235485318057400453844274305500360429020205681876355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32115141935277918453990847058422232198005660235485318057400453844274305500360429020205681876355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32115141935277918453990847058422232198005660235485318057400453844274305500360429020205681876355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10707631575189367995710945193009103499145110505594152506012355681864798601780803634689907147169 : Int) * 32115141935277918453990847058422232198005660235485318057400453844274305500360429020205681876355 = (10707631575189367995710945193009103499145110505594152506012355681864798601780803634689907147169 : Int) * 32115141935277918453990847058422232198005660235485318057400453844274305500360429020205681876355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH2)) = q11EdgeS004G023082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P00LogY ^ 2) 1 4 q11EdgeS004G023082P00LogH2 q11EdgeS004G023082P00LogH1 q11EdgeS004G023082P00LogH2_exact hBridge32
theorem q11EdgeS004G023082P00LogH0_exact : hsum (q11EdgeS004G023082P00LogY ^ 2) 0 6 = q11EdgeS004G023082P00LogH0 := by
  have hBridge1 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt2 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge6 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge8 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P00LogH0 = N3.frac (777461326534561465892623436370517351394074098499721815188184741431161484546720714059401126392794137682260315564879372) (777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P00LogH1 = N3.frac (10707631575189367995710945193009103499145110505594152506012355681864798601780803634689907147169) (32115141935277918453990847058422232198005660235485318057400453844274305500360429020205681876355) := rfl
  have hInt19 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32115141935277918453990847058422232198005660235485318057400453844274305500360429020205681876355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29208153984027800769 : Int) * (10707631575189367995710945193009103499145110505594152506012355681864798601780803634689907147169 : Int) * (777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385 : Int) = (104250050617456404923441894834166416098302035503122308240077955601351591480472989977483107718552225388841964790987 : Int) * 72615940298557198906561 * 32115141935277918453990847058422232198005660235485318057400453844274305500360429020205681876355 := rfl
  have hBridge23 : ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH1) = N3.frac (104250050617456404923441894834166416098302035503122308240077955601351591480472989977483107718552225388841964790987) (777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385 + (104250050617456404923441894834166416098302035503122308240077955601351591480472989977483107718552225388841964790987 : Int) * 1) * (777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385 : Int) = (777461326534561465892623436370517351394074098499721815188184741431161484546720714059401126392794137682260315564879372 : Int) * 1 * 777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH1)) = N3.frac (777461326534561465892623436370517351394074098499721815188184741431161484546720714059401126392794137682260315564879372) (777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (777461326534561465892623436370517351394074098499721815188184741431161484546720714059401126392794137682260315564879372 : Int) * 777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385 = (777461326534561465892623436370517351394074098499721815188184741431161484546720714059401126392794137682260315564879372 : Int) * 777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P00LogY ^ 2) * q11EdgeS004G023082P00LogH1)) = q11EdgeS004G023082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P00LogY ^ 2) 0 5 q11EdgeS004G023082P00LogH1 q11EdgeS004G023082P00LogH0 q11EdgeS004G023082P00LogH1_exact hBridge32
theorem q11EdgeS004G023082P00LogP0_exact : (q11EdgeS004G023082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P00LogP0 := by
  have hBridge1 : q11EdgeS004G023082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082P00LogP1_exact : (q11EdgeS004G023082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P00LogP1 := by
  have hBridge1 : q11EdgeS004G023082P00LogP1 = N3.frac (29208153984027800769) (72615940298557198906561) := rfl
  have hBridge2 : q11EdgeS004G023082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt4 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge8 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge10 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29208153984027800769 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 1 * 72615940298557198906561 := rfl
  have hBridge15 : (q11EdgeS004G023082P00LogP0 * (q11EdgeS004G023082P00LogY ^ 2)) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29208153984027800769 : Int) * 72615940298557198906561 = (29208153984027800769 : Int) * 72615940298557198906561 := rfl
  have hBridge19 : (q11EdgeS004G023082P00LogP0 * (q11EdgeS004G023082P00LogY ^ 2)) = q11EdgeS004G023082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P00LogY ^ 2) 0 q11EdgeS004G023082P00LogP0 q11EdgeS004G023082P00LogP1 q11EdgeS004G023082P00LogP0_exact hBridge19
theorem q11EdgeS004G023082P00LogP2_exact : (q11EdgeS004G023082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P00LogP2 := by
  have hBridge1 : q11EdgeS004G023082P00LogP2 = N3.frac (853116259154679090539652000274756991361) (5273074785443623373870199383611828774008846721) := rfl
  have hBridge2 : q11EdgeS004G023082P00LogP1 = N3.frac (29208153984027800769) (72615940298557198906561) := rfl
  have hBridge3 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt4 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge8 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge10 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge9.trans hBridge8
  have hInt11 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5273074785443623373870199383611828774008846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29208153984027800769 : Int) * (29208153984027800769 : Int) * (5273074785443623373870199383611828774008846721 : Int) = (853116259154679090539652000274756991361 : Int) * 72615940298557198906561 * 72615940298557198906561 := rfl
  have hBridge15 : (q11EdgeS004G023082P00LogP1 * (q11EdgeS004G023082P00LogY ^ 2)) = N3.frac (853116259154679090539652000274756991361) (5273074785443623373870199383611828774008846721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5273074785443623373870199383611828774008846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5273074785443623373870199383611828774008846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (853116259154679090539652000274756991361 : Int) * 5273074785443623373870199383611828774008846721 = (853116259154679090539652000274756991361 : Int) * 5273074785443623373870199383611828774008846721 := rfl
  have hBridge19 : (q11EdgeS004G023082P00LogP1 * (q11EdgeS004G023082P00LogY ^ 2)) = q11EdgeS004G023082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P00LogY ^ 2) 1 q11EdgeS004G023082P00LogP1 q11EdgeS004G023082P00LogP2 q11EdgeS004G023082P00LogP1_exact hBridge19
theorem q11EdgeS004G023082P00LogP3_exact : (q11EdgeS004G023082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P00LogP3 := by
  have hBridge1 : q11EdgeS004G023082P00LogP3 = N3.frac (24917951063667633838638136650463935462452672187871962156609) (382909283809601465866419298264943334655316514791712349427481850236481) := rfl
  have hBridge2 : q11EdgeS004G023082P00LogP2 = N3.frac (853116259154679090539652000274756991361) (5273074785443623373870199383611828774008846721) := rfl
  have hBridge3 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt4 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge8 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge10 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge9.trans hBridge8
  have hInt11 : (5273074785443623373870199383611828774008846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (382909283809601465866419298264943334655316514791712349427481850236481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (853116259154679090539652000274756991361 : Int) * (29208153984027800769 : Int) * (382909283809601465866419298264943334655316514791712349427481850236481 : Int) = (24917951063667633838638136650463935462452672187871962156609 : Int) * 5273074785443623373870199383611828774008846721 * 72615940298557198906561 := rfl
  have hBridge15 : (q11EdgeS004G023082P00LogP2 * (q11EdgeS004G023082P00LogY ^ 2)) = N3.frac (24917951063667633838638136650463935462452672187871962156609) (382909283809601465866419298264943334655316514791712349427481850236481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (382909283809601465866419298264943334655316514791712349427481850236481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (382909283809601465866419298264943334655316514791712349427481850236481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24917951063667633838638136650463935462452672187871962156609 : Int) * 382909283809601465866419298264943334655316514791712349427481850236481 = (24917951063667633838638136650463935462452672187871962156609 : Int) * 382909283809601465866419298264943334655316514791712349427481850236481 := rfl
  have hBridge19 : (q11EdgeS004G023082P00LogP2 * (q11EdgeS004G023082P00LogY ^ 2)) = q11EdgeS004G023082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P00LogY ^ 2) 2 q11EdgeS004G023082P00LogP2 q11EdgeS004G023082P00LogP3 q11EdgeS004G023082P00LogP2_exact hBridge19
theorem q11EdgeS004G023082P00LogP4_exact : (q11EdgeS004G023082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P00LogP4 := by
  have hBridge1 : q11EdgeS004G023082P00LogP4 = N3.frac (727807351634073575157346032322709174137565881188261002859384148301748628632321) (27805317692881314678779954163136131773165073796956985331082644021016714718926778372472451841) := rfl
  have hBridge2 : q11EdgeS004G023082P00LogP3 = N3.frac (24917951063667633838638136650463935462452672187871962156609) (382909283809601465866419298264943334655316514791712349427481850236481) := rfl
  have hBridge3 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt4 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge8 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge10 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge9.trans hBridge8
  have hInt11 : (382909283809601465866419298264943334655316514791712349427481850236481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27805317692881314678779954163136131773165073796956985331082644021016714718926778372472451841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24917951063667633838638136650463935462452672187871962156609 : Int) * (29208153984027800769 : Int) * (27805317692881314678779954163136131773165073796956985331082644021016714718926778372472451841 : Int) = (727807351634073575157346032322709174137565881188261002859384148301748628632321 : Int) * 382909283809601465866419298264943334655316514791712349427481850236481 * 72615940298557198906561 := rfl
  have hBridge15 : (q11EdgeS004G023082P00LogP3 * (q11EdgeS004G023082P00LogY ^ 2)) = N3.frac (727807351634073575157346032322709174137565881188261002859384148301748628632321) (27805317692881314678779954163136131773165073796956985331082644021016714718926778372472451841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27805317692881314678779954163136131773165073796956985331082644021016714718926778372472451841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27805317692881314678779954163136131773165073796956985331082644021016714718926778372472451841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (727807351634073575157346032322709174137565881188261002859384148301748628632321 : Int) * 27805317692881314678779954163136131773165073796956985331082644021016714718926778372472451841 = (727807351634073575157346032322709174137565881188261002859384148301748628632321 : Int) * 27805317692881314678779954163136131773165073796956985331082644021016714718926778372472451841 := rfl
  have hBridge19 : (q11EdgeS004G023082P00LogP3 * (q11EdgeS004G023082P00LogY ^ 2)) = q11EdgeS004G023082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P00LogY ^ 2) 3 q11EdgeS004G023082P00LogP3 q11EdgeS004G023082P00LogP4 q11EdgeS004G023082P00LogP3_exact hBridge19
theorem q11EdgeS004G023082P00LogP5_exact : (q11EdgeS004G023082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P00LogP5 := by
  have hBridge1 : q11EdgeS004G023082P00LogP5 = N3.frac (21257909197235488608440440592845084253957164827895755507984352792658368119742861743237537942054849) (2019109289568685738929090894742034246696041029777191410077778346689766579104520106673827644896300221965899931428801) := rfl
  have hBridge2 : q11EdgeS004G023082P00LogP4 = N3.frac (727807351634073575157346032322709174137565881188261002859384148301748628632321) (27805317692881314678779954163136131773165073796956985331082644021016714718926778372472451841) := rfl
  have hBridge3 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt4 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge8 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge10 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge9.trans hBridge8
  have hInt11 : (27805317692881314678779954163136131773165073796956985331082644021016714718926778372472451841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2019109289568685738929090894742034246696041029777191410077778346689766579104520106673827644896300221965899931428801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (727807351634073575157346032322709174137565881188261002859384148301748628632321 : Int) * (29208153984027800769 : Int) * (2019109289568685738929090894742034246696041029777191410077778346689766579104520106673827644896300221965899931428801 : Int) = (21257909197235488608440440592845084253957164827895755507984352792658368119742861743237537942054849 : Int) * 27805317692881314678779954163136131773165073796956985331082644021016714718926778372472451841 * 72615940298557198906561 := rfl
  have hBridge15 : (q11EdgeS004G023082P00LogP4 * (q11EdgeS004G023082P00LogY ^ 2)) = N3.frac (21257909197235488608440440592845084253957164827895755507984352792658368119742861743237537942054849) (2019109289568685738929090894742034246696041029777191410077778346689766579104520106673827644896300221965899931428801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2019109289568685738929090894742034246696041029777191410077778346689766579104520106673827644896300221965899931428801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2019109289568685738929090894742034246696041029777191410077778346689766579104520106673827644896300221965899931428801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21257909197235488608440440592845084253957164827895755507984352792658368119742861743237537942054849 : Int) * 2019109289568685738929090894742034246696041029777191410077778346689766579104520106673827644896300221965899931428801 = (21257909197235488608440440592845084253957164827895755507984352792658368119742861743237537942054849 : Int) * 2019109289568685738929090894742034246696041029777191410077778346689766579104520106673827644896300221965899931428801 := rfl
  have hBridge19 : (q11EdgeS004G023082P00LogP4 * (q11EdgeS004G023082P00LogY ^ 2)) = q11EdgeS004G023082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P00LogY ^ 2) 4 q11EdgeS004G023082P00LogP4 q11EdgeS004G023082P00LogP5 q11EdgeS004G023082P00LogP4_exact hBridge19
theorem q11EdgeS004G023082P00LogP6_exact : (q11EdgeS004G023082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P00LogP6 := by
  have hBridge1 : q11EdgeS004G023082P00LogP6 = N3.frac (620904285211334964607821590186028853686214540873377886052498372485503991395209256469318614539303183070324218242378881) (146619519627581923276773708085040084726815161797682821065045831454854175686549186679932619734902977161772729888389888289343170795623263361) := rfl
  have hBridge2 : q11EdgeS004G023082P00LogP5 = N3.frac (21257909197235488608440440592845084253957164827895755507984352792658368119742861743237537942054849) (2019109289568685738929090894742034246696041029777191410077778346689766579104520106673827644896300221965899931428801) := rfl
  have hBridge3 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hInt4 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge8 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge10 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge9.trans hBridge8
  have hInt11 : (2019109289568685738929090894742034246696041029777191410077778346689766579104520106673827644896300221965899931428801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146619519627581923276773708085040084726815161797682821065045831454854175686549186679932619734902977161772729888389888289343170795623263361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21257909197235488608440440592845084253957164827895755507984352792658368119742861743237537942054849 : Int) * (29208153984027800769 : Int) * (146619519627581923276773708085040084726815161797682821065045831454854175686549186679932619734902977161772729888389888289343170795623263361 : Int) = (620904285211334964607821590186028853686214540873377886052498372485503991395209256469318614539303183070324218242378881 : Int) * 2019109289568685738929090894742034246696041029777191410077778346689766579104520106673827644896300221965899931428801 * 72615940298557198906561 := rfl
  have hBridge15 : (q11EdgeS004G023082P00LogP5 * (q11EdgeS004G023082P00LogY ^ 2)) = N3.frac (620904285211334964607821590186028853686214540873377886052498372485503991395209256469318614539303183070324218242378881) (146619519627581923276773708085040084726815161797682821065045831454854175686549186679932619734902977161772729888389888289343170795623263361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146619519627581923276773708085040084726815161797682821065045831454854175686549186679932619734902977161772729888389888289343170795623263361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146619519627581923276773708085040084726815161797682821065045831454854175686549186679932619734902977161772729888389888289343170795623263361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (620904285211334964607821590186028853686214540873377886052498372485503991395209256469318614539303183070324218242378881 : Int) * 146619519627581923276773708085040084726815161797682821065045831454854175686549186679932619734902977161772729888389888289343170795623263361 = (620904285211334964607821590186028853686214540873377886052498372485503991395209256469318614539303183070324218242378881 : Int) * 146619519627581923276773708085040084726815161797682821065045831454854175686549186679932619734902977161772729888389888289343170795623263361 := rfl
  have hBridge19 : (q11EdgeS004G023082P00LogP5 * (q11EdgeS004G023082P00LogY ^ 2)) = q11EdgeS004G023082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P00LogY ^ 2) 5 q11EdgeS004G023082P00LogP5 q11EdgeS004G023082P00LogP6 q11EdgeS004G023082P00LogP5_exact hBridge19
def q11EdgeS004G023082P00LogPositive : QI := ⟨((740069041147 : Rat) / 549755813888), ((185017260287 : Rat) / 137438953472)⟩
theorem q11EdgeS004G023082P00LogPositive_exact : logPos q11EdgeS004G023082P00LogArgument q11EdgeS004G023082P00LogK = q11EdgeS004G023082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082P00LogArgument q11EdgeS004G023082P00LogK q11EdgeS004G023082P00LogDown q11EdgeS004G023082P00LogUp q11EdgeS004G023082P00LogY q11EdgeS004G023082P00LogH0 q11EdgeS004G023082P00LogP6 q11EdgeS004G023082P00LogPositive
    q11EdgeS004G023082P00LogDown_exact q11EdgeS004G023082P00LogUp_exact q11EdgeS004G023082P00LogY_exact q11EdgeS004G023082P00LogH0_exact q11EdgeS004G023082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P00LogDown = N3.frac (132034496609) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G023082P00LogUp = N3.frac (1056275972873) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082P00LogY = N3.frac (-5404456863) (269473450081) := rfl
  have hBridge7 : q11EdgeS004G023082P00LogH0 = N3.frac (777461326534561465892623436370517351394074098499721815188184741431161484546720714059401126392794137682260315564879372) (777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385) := rfl
  have hBridge8 : q11EdgeS004G023082P00LogP6 = N3.frac (620904285211334964607821590186028853686214540873377886052498372485503991395209256469318614539303183070324218242378881) (146619519627581923276773708085040084726815161797682821065045831454854175686549186679932619734902977161772729888389888289343170795623263361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (132034496609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132034496608 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (269473450081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269473450080 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-5404456863 : Int) * 1 < (0 : Int) * 269473450081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5404456862 rfl
  have hBridge16 : q11EdgeS004G023082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G023082P00LogY) = N3.frac (5404456863) (269473450081) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-5404456863) (269473450081))
  have hInt18 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-5404456863 : Int) * (777461326534561465892623436370517351394074098499721815188184741431161484546720714059401126392794137682260315564879372 : Int) * (209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185 : Int) = (-4201756201906794721038729151767286310602286379167359567684602662339521127219793207242591007203466711143058675807158043772530036 : Int) * 269473450081 * 777357076483944009487699994475683184977975796464218692879944663475560132955240241069423643285075585456871473600088385 := rfl
  have hBridge22 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogH0) = N3.frac (-4201756201906794721038729151767286310602286379167359567684602662339521127219793207242591007203466711143058675807158043772530036) (209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4201756201906794721038729151767286310602286379167359567684602662339521127219793207242591007203466711143058675807158043772530036 : Int) * (209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185 : Int) = (-8403512403813589442077458303534572621204572758334719135369205324679042254439586414485182014406933422286117351614316087545060072 : Int) * 1 * 209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogH0)) = N3.frac (-8403512403813589442077458303534572621204572758334719135369205324679042254439586414485182014406933422286117351614316087545060072) (209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (146619519627581923276773708085040084726815161797682821065045831454854175686549186679932619734902977161772729888389888289343170795623263361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39510067803263397112861651772387315374515436024801819903742883116526786317003716159945972928576932869581246789046129263403483419672642512592749782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5404456863 : Int) * (620904285211334964607821590186028853686214540873377886052498372485503991395209256469318614539303183070324218242378881 : Int) * (39510067803263397112861651772387315374515436024801819903742883116526786317003716159945972928576932869581246789046129263403483419672642512592749782241 : Int) = (3355650425476508654866603496560457085020485023913521130268856807475612414309731611446736135280588670982159132915134340866710303 : Int) * 269473450081 * 146619519627581923276773708085040084726815161797682821065045831454854175686549186679932619734902977161772729888389888289343170795623263361 := rfl
  have hBridge32 : ((-q11EdgeS004G023082P00LogY) * q11EdgeS004G023082P00LogP6) = N3.frac (3355650425476508654866603496560457085020485023913521130268856807475612414309731611446736135280588670982159132915134340866710303) (39510067803263397112861651772387315374515436024801819903742883116526786317003716159945972928576932869581246789046129263403483419672642512592749782241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (269473450081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-5404456863 : Int) * (-5404456863 : Int) * (72615940298557198906561 : Int) = (29208153984027800769 : Int) * 269473450081 * 269473450081 := rfl
  have hBridge37 : (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) = N3.frac (29208153984027800769) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G023082P00LogY ^ 2) = (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogY) := pow_two q11EdgeS004G023082P00LogY
  have hBridge39 : (q11EdgeS004G023082P00LogY ^ 2) = N3.frac (29208153984027800769) (72615940298557198906561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 72615940298557198906561 - (29208153984027800769 : Int) * 1) * (72615940298557198906561 : Int) = (72586732144573171105792 : Int) * 1 * 72615940298557198906561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G023082P00LogY ^ 2)) = N3.frac (72586732144573171105792) (72615940298557198906561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39510067803263397112861651772387315374515436024801819903742883116526786317003716159945972928576932869581246789046129263403483419672642512592749782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72615940298557198906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (39494175753397039802911955445785853496116215035494313265984802775507699347366051438778252923375224613429853992079916817776596570129187270188966346752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (72586732144573171105792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3355650425476508654866603496560457085020485023913521130268856807475612414309731611446736135280588670982159132915134340866710303 : Int) * 72615940298557198906561 * (39494175753397039802911955445785853496116215035494313265984802775507699347366051438778252923375224613429853992079916817776596570129187270188966346752 : Int) = (3355650425476508654866603496560457085020485023913521130268856807475612414309731611446736135280588670982159132915134340866710303 : Int) * 39510067803263397112861651772387315374515436024801819903742883116526786317003716159945972928576932869581246789046129263403483419672642512592749782241 * (72586732144573171105792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G023082P00LogY) * q11EdgeS004G023082P00LogP6) / ((1 : Rat) - (q11EdgeS004G023082P00LogY ^ 2))) = N3.frac (3355650425476508654866603496560457085020485023913521130268856807475612414309731611446736135280588670982159132915134340866710303) (39494175753397039802911955445785853496116215035494313265984802775507699347366051438778252923375224613429853992079916817776596570129187270188966346752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39494175753397039802911955445785853496116215035494313265984802775507699347366051438778252923375224613429853992079916817776596570129187270188966346752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19747087876698519901455977722892926748058107517747156632992401387753849673683025719389126461687612306714926996039958408888298285064593635094483173376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3355650425476508654866603496560457085020485023913521130268856807475612414309731611446736135280588670982159132915134340866710303 : Int) * (19747087876698519901455977722892926748058107517747156632992401387753849673683025719389126461687612306714926996039958408888298285064593635094483173376 : Int) = (3355650425476508654866603496560457085020485023913521130268856807475612414309731611446736135280588670982159132915134340866710303 : Int) * 1 * 39494175753397039802911955445785853496116215035494313265984802775507699347366051438778252923375224613429853992079916817776596570129187270188966346752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G023082P00LogY) * q11EdgeS004G023082P00LogP6) / ((1 : Rat) - (q11EdgeS004G023082P00LogY ^ 2)))) = N3.frac (3355650425476508654866603496560457085020485023913521130268856807475612414309731611446736135280588670982159132915134340866710303) (19747087876698519901455977722892926748058107517747156632992401387753849673683025719389126461687612306714926996039958408888298285064593635094483173376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G023082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G023082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G023082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G023082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1056275972873 : Int) * 137438953472 - (132034496609 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G023082P00LogUp - q11EdgeS004G023082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1056275972872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (132034496609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1056275972872 : Int) = (1 : Int) * 1099511627776 * (132034496609 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G023082P00LogUp - q11EdgeS004G023082P00LogDown) / q11EdgeS004G023082P00LogDown) = N3.frac (1) (1056275972872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19747087876698519901455977722892926748058107517747156632992401387753849673683025719389126461687612306714926996039958408888298285064593635094483173376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8403512403813589442077458303534572621204572758334719135369205324679042254439586414485182014406933422286117351614316087545060072 : Int) * 19747087876698519901455977722892926748058107517747156632992401387753849673683025719389126461687612306714926996039958408888298285064593635094483173376 - (3355650425476508654866603496560457085020485023913521130268856807475612414309731611446736135280588670982159132915134340866710303 : Int) * 209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185) * (7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760 : Int) = (-304991751964607615719438671352480908036346632750475503122461593734157456858950877338299060231155265451166819630134268949037324268597012485281337035167 : Int) * 209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185 * 19747087876698519901455977722892926748058107517747156632992401387753849673683025719389126461687612306714926996039958408888298285064593635094483173376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P00LogY) * q11EdgeS004G023082P00LogP6) / ((1 : Rat) - (q11EdgeS004G023082P00LogY ^ 2))))) = N3.frac (-304991751964607615719438671352480908036346632750475503122461593734157456858950877338299060231155265451166819630134268949037324268597012485281337035167) (7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G023082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (725043185475247398572974340754869155693280353005662470216948941639445507466122141071778649115536760147595109317339323751639827704417090369355776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-304991751964607615719438671352480908036346632750475503122461593734157456858950877338299060231155265451166819630134268949037324268597012485281337035167 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760) * (725043185475247398572974340754869155693280353005662470216948941639445507466122141071778649115536760147595109317339323751639827704417090369355776000000000000000000000 : Int) = (976036999536299277573110989921125337540373334036907884981394600101701252919526899772572683213583459047566199225756651633091822876505073722262854522534511630421425809 : Int) * 7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P00LogY) * q11EdgeS004G023082P00LogP6) / ((1 : Rat) - (q11EdgeS004G023082P00LogY ^ 2))))) + ((q11EdgeS004G023082P00LogK : Rat) * L2.lo)) = N3.frac (976036999536299277573110989921125337540373334036907884981394600101701252919526899772572683213583459047566199225756651633091822876505073722262854522534511630421425809) (725043185475247398572974340754869155693280353005662470216948941639445507466122141071778649115536760147595109317339323751639827704417090369355776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19747087876698519901455977722892926748058107517747156632992401387753849673683025719389126461687612306714926996039958408888298285064593635094483173376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8403512403813589442077458303534572621204572758334719135369205324679042254439586414485182014406933422286117351614316087545060072 : Int) * 19747087876698519901455977722892926748058107517747156632992401387753849673683025719389126461687612306714926996039958408888298285064593635094483173376 + (3355650425476508654866603496560457085020485023913521130268856807475612414309731611446736135280588670982159132915134340866710303 : Int) * 209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185) * (7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760 : Int) = (-304991751964607615716854820524863996372099348058123951166995820265744045588643857596542838672136772110352832805968215672381061736252359042813970101857 : Int) * 209477093345008185038682714844846988515533649872926852238450838399123697451427654109183738194221966629924104619606326772485409185 * 19747087876698519901455977722892926748058107517747156632992401387753849673683025719389126461687612306714926996039958408888298285064593635094483173376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P00LogY) * q11EdgeS004G023082P00LogP6) / ((1 : Rat) - (q11EdgeS004G023082P00LogY ^ 2))))) = N3.frac (-304991751964607615716854820524863996372099348058123951166995820265744045588643857596542838672136772110352832805968215672381061736252359042813970101857) (7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1056275972872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-304991751964607615716854820524863996372099348058123951166995820265744045588643857596542838672136772110352832805968215672381061736252359042813970101857 : Int) * 1056275972872 + (1 : Int) * 7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760) * (7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760 : Int) = (-304991751957410037595431225328116326330666455819737514253461937176429079631619719391642996088865218759959157263245596757954728185192246522119945991777 : Int) * 7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760 * 1056275972872 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P00LogY) * q11EdgeS004G023082P00LogP6) / ((1 : Rat) - (q11EdgeS004G023082P00LogY ^ 2))))) + ((q11EdgeS004G023082P00LogUp - q11EdgeS004G023082P00LogDown) / q11EdgeS004G023082P00LogDown)) = N3.frac (-304991751957410037595431225328116326330666455819737514253461937176429079631619719391642996088865218759959157263245596757954728185192246522119945991777) (7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G023082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (725043185475247398572974340754869155693280353005662470216948941639445507466122141071778649115536760147595109317339323751639827704417090369355776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-304991751957410037595431225328116326330666455819737514253461937176429079631619719391642996088865218759959157263245596757954728185192246522119945991777 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760) * (725043185475247398572974340754869155693280353005662470216948941639445507466122141071778649115536760147595109317339323751639827704417090369355776000000000000000000000 : Int) = (976036999536985692114280414329982916011538159455128933571578277712708341374225014836738421165913664630674842732988185987039757014837014748760254875288125779421856111 : Int) * 7602628832528930162060551423313776798002371394332655303702074534285232124367964901964813687749730738085246893475383987421994839749868549511376021749760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P00LogY) * q11EdgeS004G023082P00LogP6) / ((1 : Rat) - (q11EdgeS004G023082P00LogY ^ 2))))) + ((q11EdgeS004G023082P00LogUp - q11EdgeS004G023082P00LogDown) / q11EdgeS004G023082P00LogDown)) + ((q11EdgeS004G023082P00LogK : Rat) * L2.hi)) = N3.frac (976036999536985692114280414329982916011538159455128933571578277712708341374225014836738421165913664630674842732988185987039757014837014748760254875288125779421856111) (725043185475247398572974340754869155693280353005662470216948941639445507466122141071778649115536760147595109317339323751639827704417090369355776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (725043185475247398572974340754869155693280353005662470216948941639445507466122141071778649115536760147595109317339323751639827704417090369355776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1480138082294 : Int) * 725043185475247398572974340754869155693280353005662470216948941639445507466122141071778649115536760147595109317339323751639827704417090369355776000000000000000000000 ≤ (976036999536299277573110989921125337540373334036907884981394600101701252919526899772572683213583459047566199225756651633091822876505073722262854522534511630421425809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93736354489602435910329277990430865756166287700863618476321937988008846004411613914640326094876820889288802133178762412683821870560073359974011901865612120407670784 rfl
  have hInt115 : (976036999536299277573110989921125337540373334036907884981394600101701252919526899772572683213583459047566199225756651633091822876505073722262854522534511630421425809 : Int) * 1099511627776 < ((1480138082294 : Int)+1) * 725043185475247398572974340754869155693280353005662470216948941639445507466122141071778649115536760147595109317339323751639827704417090369355776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 631306830985644962662645062764438289937114065304798851740627003651436661461710527157138323020659939258306307184160561338956005833857017009381764098134387879592329215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P00LogY) * q11EdgeS004G023082P00LogP6) / ((1 : Rat) - (q11EdgeS004G023082P00LogY ^ 2))))) + ((q11EdgeS004G023082P00LogK : Rat) * L2.lo))) = N3.frac (1480138082294) 1099511627776 := root129_rdn_cert (1480138082294 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (725043185475247398572974340754869155693280353005662470216948941639445507466122141071778649115536760147595109317339323751639827704417090369355776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1480138082296 : Int)-1) * 725043185475247398572974340754869155693280353005662470216948941639445507466122141071778649115536760147595109317339323751639827704417090369355776000000000000000000000 < (976036999536985692114280414329982916011538159455128933571578277712708341374225014836738421165913664630674842732988185987039757014837014748760254875288125779421856111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123413938504665035721337594619652384445971040273646453163783757848104267418106696257707109915847933633131657643197035050836429623935992679101132736353736796862939135 rfl
  have hInt119 : (976036999536985692114280414329982916011538159455128933571578277712708341374225014836738421165913664630674842732988185987039757014837014748760254875288125779421856111 : Int) * 1099511627776 ≤ (1480138082296 : Int) * 725043185475247398572974340754869155693280353005662470216948941639445507466122141071778649115536760147595109317339323751639827704417090369355776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 601629246970582362851636746135216771247309312732016017053165183791341240048015444814071539199688826514463451674142288700803398080481097690254643263646263203137060864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P00LogY) * q11EdgeS004G023082P00LogP6) / ((1 : Rat) - (q11EdgeS004G023082P00LogY ^ 2))))) + ((q11EdgeS004G023082P00LogUp - q11EdgeS004G023082P00LogDown) / q11EdgeS004G023082P00LogDown)) + ((q11EdgeS004G023082P00LogK : Rat) * L2.hi))) = N3.frac (1480138082296) 1099511627776 := root129_rup_cert (1480138082296 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G023082P00LogPositive.lo = N3.frac (740069041147) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G023082P00LogPositive.hi = N3.frac (185017260287) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1480138082294 : Int) * 549755813888 = (740069041147 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P00LogY) * q11EdgeS004G023082P00LogP6) / ((1 : Rat) - (q11EdgeS004G023082P00LogY ^ 2))))) + ((q11EdgeS004G023082P00LogK : Rat) * L2.lo))) = q11EdgeS004G023082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1480138082296 : Int) * 137438953472 = (185017260287 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G023082P00LogY * q11EdgeS004G023082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P00LogY) * q11EdgeS004G023082P00LogP6) / ((1 : Rat) - (q11EdgeS004G023082P00LogY ^ 2))))) + ((q11EdgeS004G023082P00LogUp - q11EdgeS004G023082P00LogDown) / q11EdgeS004G023082P00LogDown)) + ((q11EdgeS004G023082P00LogK : Rat) * L2.hi))) = q11EdgeS004G023082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G023082P00LogValue : QI := ⟨((740069041147 : Rat) / 549755813888), ((185017260287 : Rat) / 137438953472)⟩
theorem q11EdgeS004G023082P00LogValue_exact : logI q11EdgeS004G023082P00LogArgument = q11EdgeS004G023082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082P00LogArgument q11EdgeS004G023082P00LogK q11EdgeS004G023082P00LogPositive q11EdgeS004G023082P00LogValue q11EdgeS004G023082P00LogK_exact q11EdgeS004G023082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P00LogArgument = N3.frac (512481514427472398358778832756845804128001) (133364622173725147400178332603100025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt7 : (0 : Int) * 133364622173725147400178332603100025000000 < (512481514427472398358778832756845804128001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512481514427472398358778832756845804128000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P00LogPositive.lo = N3.frac (740069041147) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G023082P00LogPositive.hi = N3.frac (185017260287) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G023082P00LogValue.lo = N3.frac (740069041147) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G023082P00LogValue.hi = N3.frac (185017260287) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (740069041147 : Int) * 549755813888 = (740069041147 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G023082P00LogPositive.lo = q11EdgeS004G023082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (185017260287 : Int) * 137438953472 = (185017260287 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G023082P00LogPositive.hi = q11EdgeS004G023082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082P00AtanMagnitude : Rat := ((652787976490928282751 : Rat) / 293852636837500000000)
def q11EdgeS004G023082P00AtanReduced : Rat := ((293852636837500000000 : Rat) / 652787976490928282751)
def q11EdgeS004G023082P00AtanRatio : Rat := ((-65082702815928282751 : Rat) / 1599428589819356565502)
def q11EdgeS004G023082P00AtanDown : Rat := ((-44740471047 : Rat) / 1099511627776)
def q11EdgeS004G023082P00AtanUp : Rat := ((-22370235523 : Rat) / 549755813888)
def q11EdgeS004G023082P00AtanIndex : Nat := 2
theorem q11EdgeS004G023082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082P00AtanArgument = q11EdgeS004G023082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082P00AtanArgument = N3.frac (652787976490928282751) (293852636837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (0 : Int) * 293852636837500000000 ≤ (652787976490928282751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 652787976490928282751 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082P00AtanMagnitude = N3.frac (652787976490928282751) (293852636837500000000) := rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (652787976490928282751 : Int) * 293852636837500000000 = (652787976490928282751 : Int) * 293852636837500000000 := rfl
  have hBridge11 : q11EdgeS004G023082P00AtanArgument = q11EdgeS004G023082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082P00AtanMagnitude = q11EdgeS004G023082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G023082P00AtanMagnitude = N3.frac (652787976490928282751) (293852636837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (1 : Int) * 293852636837500000000 < (652787976490928282751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358935339653428282750 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (652787976490928282751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (652787976490928282751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293852636837500000000 * (652787976490928282751 : Int) = (293852636837500000000 : Int) * 1 * (652787976490928282751 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082P00AtanMagnitude) = N3.frac (293852636837500000000) (652787976490928282751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082P00AtanReduced = N3.frac (293852636837500000000) (652787976490928282751) := rfl
  have hInt14 : (652787976490928282751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (652787976490928282751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293852636837500000000 : Int) * 652787976490928282751 = (293852636837500000000 : Int) * 652787976490928282751 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082P00AtanMagnitude) = q11EdgeS004G023082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082P00AtanIndex_exact : atIdx q11EdgeS004G023082P00AtanReduced = q11EdgeS004G023082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G023082P00AtanReduced = N3.frac (293852636837500000000) (652787976490928282751) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (652787976490928282751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652787976490928282750 rfl
  have hInt12 : (1 : Int) * 652787976490928282751 ≤ (293852636837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1698033118209071717249 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (652787976490928282751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652787976490928282750 rfl
  have hInt24 : (3 : Int) * 652787976490928282751 ≤ (293852636837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392457165227215151747 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (652787976490928282751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652787976490928282750 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (293852636837500000000 : Int) * 8 < (5 : Int) * 652787976490928282751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 913118787754641413754 rfl
  have hBridge37 : q11EdgeS004G023082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G023082P00AtanIndex]
theorem q11EdgeS004G023082P00AtanRatio_exact : (q11EdgeS004G023082P00AtanReduced - (q11EdgeS004G023082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082P00AtanReduced * ((q11EdgeS004G023082P00AtanIndex : Rat) / 4)) = q11EdgeS004G023082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G023082P00AtanReduced = N3.frac (293852636837500000000) (652787976490928282751) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G023082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G023082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G023082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (652787976490928282751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1305575952981856565502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293852636837500000000 : Int) * 2 - (1 : Int) * 652787976490928282751) * (1305575952981856565502 : Int) = (-65082702815928282751 : Int) * 652787976490928282751 * 2 := rfl
  have hBridge16 : (q11EdgeS004G023082P00AtanReduced - ((q11EdgeS004G023082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-65082702815928282751) (1305575952981856565502) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (652787976490928282751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (652787976490928282751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293852636837500000000 : Int) * (1 : Int) * (652787976490928282751 : Int) = (146926318418750000000 : Int) * 652787976490928282751 * 2 := rfl
  have hBridge22 : (q11EdgeS004G023082P00AtanReduced * ((q11EdgeS004G023082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (146926318418750000000) (652787976490928282751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (652787976490928282751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (652787976490928282751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 652787976490928282751 + (146926318418750000000 : Int) * 1) * (652787976490928282751 : Int) = (799714294909678282751 : Int) * 1 * 652787976490928282751 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082P00AtanReduced * ((q11EdgeS004G023082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (799714294909678282751) (652787976490928282751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1305575952981856565502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (652787976490928282751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1599428589819356565502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (799714294909678282751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-65082702815928282751 : Int) * 652787976490928282751 * (1599428589819356565502 : Int) = (-65082702815928282751 : Int) * 1305575952981856565502 * (799714294909678282751 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P00AtanReduced - ((q11EdgeS004G023082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P00AtanReduced * ((q11EdgeS004G023082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-65082702815928282751) (1599428589819356565502) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082P00AtanRatio = N3.frac (-65082702815928282751) (1599428589819356565502) := rfl
  have hInt35 : (1599428589819356565502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1599428589819356565502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-65082702815928282751 : Int) * 1599428589819356565502 = (-65082702815928282751 : Int) * 1599428589819356565502 := rfl
  have hBridge38 : ((q11EdgeS004G023082P00AtanReduced - ((q11EdgeS004G023082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P00AtanReduced * ((q11EdgeS004G023082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082P00AtanDown_exact : rdn q11EdgeS004G023082P00AtanRatio = q11EdgeS004G023082P00AtanDown := by
  have hBridge1 : q11EdgeS004G023082P00AtanRatio = N3.frac (-65082702815928282751) (1599428589819356565502) := rfl
  have hInt2 : 0 < (1599428589819356565502 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-44740471047 : Int) * 1599428589819356565502 ≤ (-65082702815928282751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1353996310983196728818 rfl
  have hInt4 : (-65082702815928282751 : Int) * 1099511627776 < ((-44740471047 : Int)+1) * 1599428589819356565502 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245432278836159836683 rfl
  have hBridge5 : (rdn q11EdgeS004G023082P00AtanRatio) = N3.frac (-44740471047) 1099511627776 := root129_rdn_cert (-44740471047 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-44740471047 : Int) * 1099511627776 = (-44740471047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082P00AtanRatio) = q11EdgeS004G023082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082P00AtanUp_exact : rup q11EdgeS004G023082P00AtanRatio = q11EdgeS004G023082P00AtanUp := by
  have hBridge1 : q11EdgeS004G023082P00AtanRatio = N3.frac (-65082702815928282751) (1599428589819356565502) := rfl
  have hInt2 : 0 < (1599428589819356565502 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-44740471046 : Int)-1) * 1599428589819356565502 < (-65082702815928282751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1353996310983196728817 rfl
  have hInt4 : (-65082702815928282751 : Int) * 1099511627776 ≤ (-44740471046 : Int) * 1599428589819356565502 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245432278836159836684 rfl
  have hBridge5 : (rup q11EdgeS004G023082P00AtanRatio) = N3.frac (-44740471046) 1099511627776 := root129_rup_cert (-44740471046 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P00AtanUp = N3.frac (-22370235523) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-44740471046 : Int) * 549755813888 = (-22370235523 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082P00AtanRatio) = q11EdgeS004G023082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082P00AtanH0 : Rat := ((993618042193054501651438267940377041985344067466966280152459036961113370606877167431277037843340657916753346742601991229197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G023082P00AtanH1 : Rat := ((821538992663930926992266843572384795701150835487545172814811245498667488550962176355008681023335721 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G023082P00AtanH2 : Rat := ((135886528307488033512143192602158021248284738565051803024733018437607750957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G023082P00AtanH3 : Rat := ((16055842310514975574570961678356617705996830205351 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G023082P00AtanH4 : Rat := ((13280168628015353914282055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G023082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P00AtanP1 : Rat := ((2001709749507445276209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G023082P00AtanP2 : Rat := ((4006841921273159314200606831428828301411681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G023082P00AtanP3 : Rat := ((8020534538547626496731767397319673160192686399713155769663997329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G023082P00AtanP4 : Rat := ((16054782182071982623575820122550564976968961677849116361456182015677449528737443245761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G023082P00AtanP5 : Rat := ((32137014020071904016227165330320521177198102735264990053998328306165734925525217550736825394874652113400049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G023082P00AtanP6 : Rat := ((64328974284035387906222063843892322864292004340747621764683791482913427942320151393670427590659828602346304954994774454919134241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G023082P00AtanH6_exact : hsum (-q11EdgeS004G023082P00AtanDown ^ 2) 6 0 = q11EdgeS004G023082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44740471047 : Int) * (-44740471047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00AtanDown ^ 2) = (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) := pow_two q11EdgeS004G023082P00AtanDown
  have hBridge8 : (q11EdgeS004G023082P00AtanDown ^ 2) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P00AtanDown ^ 2)) = N3.frac (-2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082P00AtanH5_exact : hsum (-q11EdgeS004G023082P00AtanDown ^ 2) 5 1 = q11EdgeS004G023082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44740471047 : Int) * (-44740471047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00AtanDown ^ 2) = (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) := pow_two q11EdgeS004G023082P00AtanDown
  have hBridge8 : (q11EdgeS004G023082P00AtanDown ^ 2) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P00AtanDown ^ 2)) = N3.frac (-2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2001709749507445276209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH6)) = q11EdgeS004G023082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P00AtanDown ^ 2) 5 0 q11EdgeS004G023082P00AtanH6 q11EdgeS004G023082P00AtanH5 q11EdgeS004G023082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dc431e9847b0409d : q11EdgeS004G023082P00AtanH4 = N3.frac (13280168628015353914282055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanH4_exact : hsum (-q11EdgeS004G023082P00AtanDown ^ 2) 4 2 = q11EdgeS004G023082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44740471047 : Int) * (-44740471047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00AtanDown ^ 2) = (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) := pow_two q11EdgeS004G023082P00AtanDown
  have hBridge8 : (q11EdgeS004G023082P00AtanDown ^ 2) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P00AtanDown ^ 2)) = N3.frac (-2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P00AtanH4 = N3.frac (13280168628015353914282055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dc431e9847b0409d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2001709749507445276209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2001709749507445276209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH5) = N3.frac (-2001709749507445276209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2001709749507445276209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280168628015353914282055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH5)) = N3.frac (13280168628015353914282055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280168628015353914282055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280168628015353914282055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH5)) = q11EdgeS004G023082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P00AtanDown ^ 2) 4 1 q11EdgeS004G023082P00AtanH5 q11EdgeS004G023082P00AtanH4 q11EdgeS004G023082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_185c1749fc42ac5c : q11EdgeS004G023082P00AtanH3 = N3.frac (16055842310514975574570961678356617705996830205351) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanH3_exact : hsum (-q11EdgeS004G023082P00AtanDown ^ 2) 3 3 = q11EdgeS004G023082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44740471047 : Int) * (-44740471047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00AtanDown ^ 2) = (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) := pow_two q11EdgeS004G023082P00AtanDown
  have hBridge8 : (q11EdgeS004G023082P00AtanDown ^ 2) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P00AtanDown ^ 2)) = N3.frac (-2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P00AtanH3 = N3.frac (16055842310514975574570961678356617705996830205351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_185c1749fc42ac5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P00AtanH4 = N3.frac (13280168628015353914282055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dc431e9847b0409d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2001709749507445276209 : Int) * (13280168628015353914282055 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2953671446422360809938783074642215745489681055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH4) = N3.frac (-2953671446422360809938783074642215745489681055) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2953671446422360809938783074642215745489681055 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16055842310514975574570961678356617705996830205351 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH4)) = N3.frac (16055842310514975574570961678356617705996830205351) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16055842310514975574570961678356617705996830205351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16055842310514975574570961678356617705996830205351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH4)) = q11EdgeS004G023082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P00AtanDown ^ 2) 3 2 q11EdgeS004G023082P00AtanH4 q11EdgeS004G023082P00AtanH3 q11EdgeS004G023082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c0149f486273501a : q11EdgeS004G023082P00AtanH2 = N3.frac (135886528307488033512143192602158021248284738565051803024733018437607750957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanH2_exact : hsum (-q11EdgeS004G023082P00AtanDown ^ 2) 2 4 = q11EdgeS004G023082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44740471047 : Int) * (-44740471047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00AtanDown ^ 2) = (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) := pow_two q11EdgeS004G023082P00AtanDown
  have hBridge8 : (q11EdgeS004G023082P00AtanDown ^ 2) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P00AtanDown ^ 2)) = N3.frac (-2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P00AtanH2 = N3.frac (135886528307488033512143192602158021248284738565051803024733018437607750957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0149f486273501a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P00AtanH3 = N3.frac (16055842310514975574570961678356617705996830205351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_185c1749fc42ac5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2001709749507445276209 : Int) * (16055842310514975574570961678356617705996830205351 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-32139136089511973154142991009340894086304298874171350126131812384794359 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH3) = N3.frac (-32139136089511973154142991009340894086304298874171350126131812384794359) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-32139136089511973154142991009340894086304298874171350126131812384794359 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135886528307488033512143192602158021248284738565051803024733018437607750957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH3)) = N3.frac (135886528307488033512143192602158021248284738565051803024733018437607750957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135886528307488033512143192602158021248284738565051803024733018437607750957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135886528307488033512143192602158021248284738565051803024733018437607750957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH3)) = q11EdgeS004G023082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P00AtanDown ^ 2) 2 3 q11EdgeS004G023082P00AtanH3 q11EdgeS004G023082P00AtanH2 q11EdgeS004G023082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b3b4c429e6cb682b : q11EdgeS004G023082P00AtanH1 = N3.frac (821538992663930926992266843572384795701150835487545172814811245498667488550962176355008681023335721) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanH1_exact : hsum (-q11EdgeS004G023082P00AtanDown ^ 2) 1 5 = q11EdgeS004G023082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44740471047 : Int) * (-44740471047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00AtanDown ^ 2) = (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) := pow_two q11EdgeS004G023082P00AtanDown
  have hBridge8 : (q11EdgeS004G023082P00AtanDown ^ 2) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P00AtanDown ^ 2)) = N3.frac (-2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P00AtanH1 = N3.frac (821538992663930926992266843572384795701150835487545172814811245498667488550962176355008681023335721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b3b4c429e6cb682b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P00AtanH2 = N3.frac (135886528307488033512143192602158021248284738565051803024733018437607750957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0149f486273501a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2001709749507445276209 : Int) * (135886528307488033512143192602158021248284738565051803024733018437607750957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-272005388539818243272171100964256140296801873255381204933257837629035291528145134610574149082013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH2) = N3.frac (-272005388539818243272171100964256140296801873255381204933257837629035291528145134610574149082013) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-272005388539818243272171100964256140296801873255381204933257837629035291528145134610574149082013 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821538992663930926992266843572384795701150835487545172814811245498667488550962176355008681023335721 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH2)) = N3.frac (821538992663930926992266843572384795701150835487545172814811245498667488550962176355008681023335721) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821538992663930926992266843572384795701150835487545172814811245498667488550962176355008681023335721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821538992663930926992266843572384795701150835487545172814811245498667488550962176355008681023335721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH2)) = q11EdgeS004G023082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P00AtanDown ^ 2) 1 4 q11EdgeS004G023082P00AtanH2 q11EdgeS004G023082P00AtanH1 q11EdgeS004G023082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_14d8f58bcf3a7b6c : q11EdgeS004G023082P00AtanH0 = N3.frac (993618042193054501651438267940377041985344067466966280152459036961113370606877167431277037843340657916753346742601991229197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanH0_exact : hsum (-q11EdgeS004G023082P00AtanDown ^ 2) 0 6 = q11EdgeS004G023082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44740471047 : Int) * (-44740471047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P00AtanDown ^ 2) = (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) := pow_two q11EdgeS004G023082P00AtanDown
  have hBridge8 : (q11EdgeS004G023082P00AtanDown ^ 2) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P00AtanDown ^ 2)) = N3.frac (-2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P00AtanH0 = N3.frac (993618042193054501651438267940377041985344067466966280152459036961113370606877167431277037843340657916753346742601991229197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14d8f58bcf3a7b6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P00AtanH1 = N3.frac (821538992663930926992266843572384795701150835487545172814811245498667488550962176355008681023335721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b3b4c429e6cb682b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2001709749507445276209 : Int) * (821538992663930926992266843572384795701150835487545172814811245498667488550962176355008681023335721 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-548160870405305366090613280782529631592662772284772287344815307035963869606692501136423169512407186069374466905793720563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH1) = N3.frac (-548160870405305366090613280782529631592662772284772287344815307035963869606692501136423169512407186069374466905793720563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-548160870405305366090613280782529631592662772284772287344815307035963869606692501136423169512407186069374466905793720563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993618042193054501651438267940377041985344067466966280152459036961113370606877167431277037843340657916753346742601991229197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH1)) = N3.frac (993618042193054501651438267940377041985344067466966280152459036961113370606877167431277037843340657916753346742601991229197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993618042193054501651438267940377041985344067466966280152459036961113370606877167431277037843340657916753346742601991229197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993618042193054501651438267940377041985344067466966280152459036961113370606877167431277037843340657916753346742601991229197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P00AtanDown ^ 2)) * q11EdgeS004G023082P00AtanH1)) = q11EdgeS004G023082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P00AtanDown ^ 2) 0 5 q11EdgeS004G023082P00AtanH1 q11EdgeS004G023082P00AtanH0 q11EdgeS004G023082P00AtanH1_exact hBridge33
theorem q11EdgeS004G023082P00AtanP0_exact : (q11EdgeS004G023082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G023082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0b9da83b959ae2b9 : q11EdgeS004G023082P00AtanP1 = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanP1_exact : (q11EdgeS004G023082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G023082P00AtanP1 = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b9da83b959ae2b9
  have hBridge2 : q11EdgeS004G023082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44740471047 : Int) * (-44740471047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P00AtanDown ^ 2) = (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) := pow_two q11EdgeS004G023082P00AtanDown
  have hBridge10 : (q11EdgeS004G023082P00AtanDown ^ 2) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2001709749507445276209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P00AtanP0 * (q11EdgeS004G023082P00AtanDown ^ 2)) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2001709749507445276209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2001709749507445276209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P00AtanP0 * (q11EdgeS004G023082P00AtanDown ^ 2)) = q11EdgeS004G023082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P00AtanDown ^ 2) 0 q11EdgeS004G023082P00AtanP0 q11EdgeS004G023082P00AtanP1 q11EdgeS004G023082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c680ba53ecba47b5 : q11EdgeS004G023082P00AtanP2 = N3.frac (4006841921273159314200606831428828301411681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanP2_exact : (q11EdgeS004G023082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G023082P00AtanP2 = N3.frac (4006841921273159314200606831428828301411681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c680ba53ecba47b5
  have hBridge2 : q11EdgeS004G023082P00AtanP1 = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b9da83b959ae2b9
  have hBridge3 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44740471047 : Int) * (-44740471047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P00AtanDown ^ 2) = (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) := pow_two q11EdgeS004G023082P00AtanDown
  have hBridge10 : (q11EdgeS004G023082P00AtanDown ^ 2) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2001709749507445276209 : Int) * (2001709749507445276209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4006841921273159314200606831428828301411681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P00AtanP1 * (q11EdgeS004G023082P00AtanDown ^ 2)) = N3.frac (4006841921273159314200606831428828301411681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4006841921273159314200606831428828301411681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4006841921273159314200606831428828301411681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P00AtanP1 * (q11EdgeS004G023082P00AtanDown ^ 2)) = q11EdgeS004G023082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P00AtanDown ^ 2) 1 q11EdgeS004G023082P00AtanP1 q11EdgeS004G023082P00AtanP2 q11EdgeS004G023082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_af137fa021dfdb3a : q11EdgeS004G023082P00AtanP3 = N3.frac (8020534538547626496731767397319673160192686399713155769663997329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanP3_exact : (q11EdgeS004G023082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G023082P00AtanP3 = N3.frac (8020534538547626496731767397319673160192686399713155769663997329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af137fa021dfdb3a
  have hBridge2 : q11EdgeS004G023082P00AtanP2 = N3.frac (4006841921273159314200606831428828301411681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c680ba53ecba47b5
  have hBridge3 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44740471047 : Int) * (-44740471047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P00AtanDown ^ 2) = (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) := pow_two q11EdgeS004G023082P00AtanDown
  have hBridge10 : (q11EdgeS004G023082P00AtanDown ^ 2) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4006841921273159314200606831428828301411681 : Int) * (2001709749507445276209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8020534538547626496731767397319673160192686399713155769663997329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P00AtanP2 * (q11EdgeS004G023082P00AtanDown ^ 2)) = N3.frac (8020534538547626496731767397319673160192686399713155769663997329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8020534538547626496731767397319673160192686399713155769663997329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8020534538547626496731767397319673160192686399713155769663997329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P00AtanP2 * (q11EdgeS004G023082P00AtanDown ^ 2)) = q11EdgeS004G023082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P00AtanDown ^ 2) 2 q11EdgeS004G023082P00AtanP2 q11EdgeS004G023082P00AtanP3 q11EdgeS004G023082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e5a05c95a67cf28f : q11EdgeS004G023082P00AtanP4 = N3.frac (16054782182071982623575820122550564976968961677849116361456182015677449528737443245761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanP4_exact : (q11EdgeS004G023082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G023082P00AtanP4 = N3.frac (16054782182071982623575820122550564976968961677849116361456182015677449528737443245761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5a05c95a67cf28f
  have hBridge2 : q11EdgeS004G023082P00AtanP3 = N3.frac (8020534538547626496731767397319673160192686399713155769663997329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af137fa021dfdb3a
  have hBridge3 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44740471047 : Int) * (-44740471047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P00AtanDown ^ 2) = (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) := pow_two q11EdgeS004G023082P00AtanDown
  have hBridge10 : (q11EdgeS004G023082P00AtanDown ^ 2) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8020534538547626496731767397319673160192686399713155769663997329 : Int) * (2001709749507445276209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16054782182071982623575820122550564976968961677849116361456182015677449528737443245761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P00AtanP3 * (q11EdgeS004G023082P00AtanDown ^ 2)) = N3.frac (16054782182071982623575820122550564976968961677849116361456182015677449528737443245761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16054782182071982623575820122550564976968961677849116361456182015677449528737443245761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16054782182071982623575820122550564976968961677849116361456182015677449528737443245761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P00AtanP3 * (q11EdgeS004G023082P00AtanDown ^ 2)) = q11EdgeS004G023082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P00AtanDown ^ 2) 3 q11EdgeS004G023082P00AtanP3 q11EdgeS004G023082P00AtanP4 q11EdgeS004G023082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2b2721f77e51c210 : q11EdgeS004G023082P00AtanP5 = N3.frac (32137014020071904016227165330320521177198102735264990053998328306165734925525217550736825394874652113400049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanP5_exact : (q11EdgeS004G023082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G023082P00AtanP5 = N3.frac (32137014020071904016227165330320521177198102735264990053998328306165734925525217550736825394874652113400049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b2721f77e51c210
  have hBridge2 : q11EdgeS004G023082P00AtanP4 = N3.frac (16054782182071982623575820122550564976968961677849116361456182015677449528737443245761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5a05c95a67cf28f
  have hBridge3 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44740471047 : Int) * (-44740471047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P00AtanDown ^ 2) = (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) := pow_two q11EdgeS004G023082P00AtanDown
  have hBridge10 : (q11EdgeS004G023082P00AtanDown ^ 2) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16054782182071982623575820122550564976968961677849116361456182015677449528737443245761 : Int) * (2001709749507445276209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (32137014020071904016227165330320521177198102735264990053998328306165734925525217550736825394874652113400049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P00AtanP4 * (q11EdgeS004G023082P00AtanDown ^ 2)) = N3.frac (32137014020071904016227165330320521177198102735264990053998328306165734925525217550736825394874652113400049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32137014020071904016227165330320521177198102735264990053998328306165734925525217550736825394874652113400049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (32137014020071904016227165330320521177198102735264990053998328306165734925525217550736825394874652113400049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P00AtanP4 * (q11EdgeS004G023082P00AtanDown ^ 2)) = q11EdgeS004G023082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P00AtanDown ^ 2) 4 q11EdgeS004G023082P00AtanP4 q11EdgeS004G023082P00AtanP5 q11EdgeS004G023082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_af38bf0783264fcb : q11EdgeS004G023082P00AtanP6 = N3.frac (64328974284035387906222063843892322864292004340747621764683791482913427942320151393670427590659828602346304954994774454919134241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanP6_exact : (q11EdgeS004G023082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G023082P00AtanP6 = N3.frac (64328974284035387906222063843892322864292004340747621764683791482913427942320151393670427590659828602346304954994774454919134241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_af38bf0783264fcb
  have hBridge2 : q11EdgeS004G023082P00AtanP5 = N3.frac (32137014020071904016227165330320521177198102735264990053998328306165734925525217550736825394874652113400049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b2721f77e51c210
  have hBridge3 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44740471047 : Int) * (-44740471047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2001709749507445276209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P00AtanDown ^ 2) = (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanDown) := pow_two q11EdgeS004G023082P00AtanDown
  have hBridge10 : (q11EdgeS004G023082P00AtanDown ^ 2) = N3.frac (2001709749507445276209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32137014020071904016227165330320521177198102735264990053998328306165734925525217550736825394874652113400049 : Int) * (2001709749507445276209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (64328974284035387906222063843892322864292004340747621764683791482913427942320151393670427590659828602346304954994774454919134241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P00AtanP5 * (q11EdgeS004G023082P00AtanDown ^ 2)) = N3.frac (64328974284035387906222063843892322864292004340747621764683791482913427942320151393670427590659828602346304954994774454919134241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64328974284035387906222063843892322864292004340747621764683791482913427942320151393670427590659828602346304954994774454919134241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (64328974284035387906222063843892322864292004340747621764683791482913427942320151393670427590659828602346304954994774454919134241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P00AtanP5 * (q11EdgeS004G023082P00AtanDown ^ 2)) = q11EdgeS004G023082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P00AtanDown ^ 2) 5 q11EdgeS004G023082P00AtanP5 q11EdgeS004G023082P00AtanP6 q11EdgeS004G023082P00AtanP5_exact hBridge19
def q11EdgeS004G023082P00AtanSeries : QI := ⟨((-698655410270086885138162185970640714394562934204847290781215577178273464778121945425448073332531395048631054662444030117378222830844681131227726483871114512487 : Rat) / (5005 * 2 ^ 520)), ((-698655410254462531427687014045244343514306643953183057927694348190394067894551450510020614496939713039258559543169053835987436191343178719767244794372680529817 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G023082P00AtanShifted : QI := ⟨((692979742123423761929199372663400682201187980089407516035823093277861332016674945810729142988034973885242504142297762543077586787889081966391948187464485626126007089576118857 : Rat) / (477313995361328125 * 2 ^ 520)), ((138595948424982763283050078238846846753881976530145095343161208141245942296557419195296297054867971878943054978469285066011861936487855975696800500691515535026893741710514059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G023082P00AtanPositive : QI := ⟨((376101228874139390716349224602606452288994308223897717054345065784812216685324839751561612894018413709649763377038561476437676184839523922238838876611038779272771141226063989 : Rat) / (95462799072265625 * 2 ^ 520)), ((1880506144372187008075988801540125908042901450897117612830130423072652232528418285572220981581899652131316971041287045322440197745777036600986814883554364141488271965399184823 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G023082P00AtanValue : QI := ⟨((1262038691049 : Rat) / 1099511627776), ((1262038691051 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aa3e8e60bc8ac7b2 : q11EdgeS004G023082P00AtanSeries.lo = N3.frac (-698655410270086885138162185970640714394562934204847290781215577178273464778121945425448073332531395048631054662444030117378222830844681131227726483871114512487) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a73358b98da142c2 : q11EdgeS004G023082P00AtanSeries.hi = N3.frac (-698655410254462531427687014045244343514306643953183057927694348190394067894551450510020614496939713039258559543169053835987436191343178719767244794372680529817) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanSeries_exact : atser q11EdgeS004G023082P00AtanRatio = q11EdgeS004G023082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082P00AtanRatio q11EdgeS004G023082P00AtanDown q11EdgeS004G023082P00AtanUp q11EdgeS004G023082P00AtanH0 q11EdgeS004G023082P00AtanP6 q11EdgeS004G023082P00AtanSeries
    q11EdgeS004G023082P00AtanDown_exact q11EdgeS004G023082P00AtanUp_exact q11EdgeS004G023082P00AtanH0_exact q11EdgeS004G023082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P00AtanDown = N3.frac (-44740471047) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082P00AtanUp = N3.frac (-22370235523) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G023082P00AtanH0 = N3.frac (993618042193054501651438267940377041985344067466966280152459036961113370606877167431277037843340657916753346742601991229197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14d8f58bcf3a7b6c
  have hBridge7 : q11EdgeS004G023082P00AtanP6 = N3.frac (64328974284035387906222063843892322864292004340747621764683791482913427942320151393670427590659828602346304954994774454919134241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_af38bf0783264fcb
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-44740471047 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44740471046 rfl
  have hBridge11 : q11EdgeS004G023082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-44740471047 : Int) * (993618042193054501651438267940377041985344067466966280152459036961113370606877167431277037843340657916753346742601991229197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-44454939248515179315629187512694267369208789648839019486086384289012195622521568728544421673865906027282434446177736150034436319559259 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanH0) = N3.frac (-44454939248515179315629187512694267369208789648839019486086384289012195622521568728544421673865906027282434446177736150034436319559259) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G023082P00AtanDown) = N3.frac (44740471047) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-44740471047) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (44740471047 : Int) * (64328974284035387906222063843892322864292004340747621764683791482913427942320151393670427590659828602346304954994774454919134241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2878108611438092826941742198560249998895432530360817293896942219951473418060895519433168464680026029209257333106376344536604732235766820327 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G023082P00AtanDown) * q11EdgeS004G023082P00AtanP6) = N3.frac (2878108611438092826941742198560249998895432530360817293896942219951473418060895519433168464680026029209257333106376344536604732235766820327) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2878108611438092826941742198560249998895432530360817293896942219951473418060895519433168464680026029209257333106376344536604732235766820327 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2878108611438092826941742198560249998895432530360817293896942219951473418060895519433168464680026029209257333106376344536604732235766820327 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G023082P00AtanDown) * q11EdgeS004G023082P00AtanP6) / (13 : Rat)) = N3.frac (2878108611438092826941742198560249998895432530360817293896942219951473418060895519433168464680026029209257333106376344536604732235766820327) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-44454939248515179315629187512694267369208789648839019486086384289012195622521568728544421673865906027282434446177736150034436319559259 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2878108611438092826941742198560249998895432530360817293896942219951473418060895519433168464680026029209257333106376344536604732235766820327 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-698655410270086885138162185970640714394562934204847290781215577178273464778121945425448073332531395048631054662444030117378222830844681131227726483871114512487 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanH0) - (((-q11EdgeS004G023082P00AtanDown) * q11EdgeS004G023082P00AtanP6) / (13 : Rat))) = N3.frac (-698655410270086885138162185970640714394562934204847290781215577178273464778121945425448073332531395048631054662444030117378222830844681131227726483871114512487) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-44454939248515179315629187512694267369208789648839019486086384289012195622521568728544421673865906027282434446177736150034436319559259 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2878108611438092826941742198560249998895432530360817293896942219951473418060895519433168464680026029209257333106376344536604732235766820327 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-698655410270086882922018555163309237649421441313454791631732528800444148477476436062813541425641845085091336858823987626250076338934895838042082662330662860697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanH0) + (((-q11EdgeS004G023082P00AtanDown) * q11EdgeS004G023082P00AtanP6) / (13 : Rat))) = N3.frac (-698655410270086882922018555163309237649421441313454791631732528800444148477476436062813541425641845085091336858823987626250076338934895838042082662330662860697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-22370235523 : Int) * 1099511627776 - (-44740471047 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G023082P00AtanUp - q11EdgeS004G023082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-698655410270086882922018555163309237649421441313454791631732528800444148477476436062813541425641845085091336858823987626250076338934895838042082662330662860697 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-698655410254462531427687014045244343514306643953183057927694348190394067894551450510020614496939713039258559543169053835987436191343178719767244794372680529817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanH0) + (((-q11EdgeS004G023082P00AtanDown) * q11EdgeS004G023082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P00AtanUp - q11EdgeS004G023082P00AtanDown)) = N3.frac (-698655410254462531427687014045244343514306643953183057927694348190394067894551450510020614496939713039258559543169053835987436191343178719767244794372680529817) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G023082P00AtanSeries.lo = N3.frac (-698655410270086885138162185970640714394562934204847290781215577178273464778121945425448073332531395048631054662444030117378222830844681131227726483871114512487) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa3e8e60bc8ac7b2
  have hBridge53 : q11EdgeS004G023082P00AtanSeries.hi = N3.frac (-698655410254462531427687014045244343514306643953183057927694348190394067894551450510020614496939713039258559543169053835987436191343178719767244794372680529817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a73358b98da142c2
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-698655410270086885138162185970640714394562934204847290781215577178273464778121945425448073332531395048631054662444030117378222830844681131227726483871114512487 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-698655410270086885138162185970640714394562934204847290781215577178273464778121945425448073332531395048631054662444030117378222830844681131227726483871114512487 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanH0) - (((-q11EdgeS004G023082P00AtanDown) * q11EdgeS004G023082P00AtanP6) / (13 : Rat))) = q11EdgeS004G023082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-698655410254462531427687014045244343514306643953183057927694348190394067894551450510020614496939713039258559543169053835987436191343178719767244794372680529817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-698655410254462531427687014045244343514306643953183057927694348190394067894551450510020614496939713039258559543169053835987436191343178719767244794372680529817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G023082P00AtanDown * q11EdgeS004G023082P00AtanH0) + (((-q11EdgeS004G023082P00AtanDown) * q11EdgeS004G023082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P00AtanUp - q11EdgeS004G023082P00AtanDown)) = q11EdgeS004G023082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_741722cf0de700b1 : q11EdgeS004G023082P00AtanShifted.lo = N3.frac (692979742123423761929199372663400682201187980089407516035823093277861332016674945810729142988034973885242504142297762543077586787889081966391948187464485626126007089576118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50c31dcd00a9e243 : q11EdgeS004G023082P00AtanShifted.hi = N3.frac (138595948424982763283050078238846846753881976530145095343161208141245942296557419195296297054867971878943054978469285066011861936487855975696800500691515535026893741710514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanShifted_exact : atanS q11EdgeS004G023082P00AtanReduced = q11EdgeS004G023082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082P00AtanReduced q11EdgeS004G023082P00AtanRatio q11EdgeS004G023082P00AtanIndex q11EdgeS004G023082P00AtanSeries q11EdgeS004G023082P00AtanShifted
    q11EdgeS004G023082P00AtanIndex_exact q11EdgeS004G023082P00AtanRatio_exact q11EdgeS004G023082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082P00AtanSeries.lo = N3.frac (-698655410270086885138162185970640714394562934204847290781215577178273464778121945425448073332531395048631054662444030117378222830844681131227726483871114512487) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa3e8e60bc8ac7b2
  have hBridge9 : q11EdgeS004G023082P00AtanSeries.hi = N3.frac (-698655410254462531427687014045244343514306643953183057927694348190394067894551450510020614496939713039258559543169053835987436191343178719767244794372680529817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a73358b98da142c2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-698655410270086885138162185970640714394562934204847290781215577178273464778121945425448073332531395048631054662444030117378222830844681131227726483871114512487 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (692979742123423761929199372663400682201187980089407516035823093277861332016674945810729142988034973885242504142297762543077586787889081966391948187464485626126007089576118857 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G023082P00AtanSeries.lo) = N3.frac (692979742123423761929199372663400682201187980089407516035823093277861332016674945810729142988034973885242504142297762543077586787889081966391948187464485626126007089576118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-698655410254462531427687014045244343514306643953183057927694348190394067894551450510020614496939713039258559543169053835987436191343178719767244794372680529817 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (138595948424982763283050078238846846753881976530145095343161208141245942296557419195296297054867971878943054978469285066011861936487855975696800500691515535026893741710514059 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G023082P00AtanSeries.hi) = N3.frac (138595948424982763283050078238846846753881976530145095343161208141245942296557419195296297054867971878943054978469285066011861936487855975696800500691515535026893741710514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082P00AtanShifted.lo = N3.frac (692979742123423761929199372663400682201187980089407516035823093277861332016674945810729142988034973885242504142297762543077586787889081966391948187464485626126007089576118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_741722cf0de700b1
  have hBridge21 : q11EdgeS004G023082P00AtanShifted.hi = N3.frac (138595948424982763283050078238846846753881976530145095343161208141245942296557419195296297054867971878943054978469285066011861936487855975696800500691515535026893741710514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50c31dcd00a9e243
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (692979742123423761929199372663400682201187980089407516035823093277861332016674945810729142988034973885242504142297762543077586787889081966391948187464485626126007089576118857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (692979742123423761929199372663400682201187980089407516035823093277861332016674945810729142988034973885242504142297762543077586787889081966391948187464485626126007089576118857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G023082P00AtanSeries.lo) = q11EdgeS004G023082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (138595948424982763283050078238846846753881976530145095343161208141245942296557419195296297054867971878943054978469285066011861936487855975696800500691515535026893741710514059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (138595948424982763283050078238846846753881976530145095343161208141245942296557419195296297054867971878943054978469285066011861936487855975696800500691515535026893741710514059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G023082P00AtanSeries.hi) = q11EdgeS004G023082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ea596bcc37b5fb20 : q11EdgeS004G023082P00AtanPositive.lo = N3.frac (376101228874139390716349224602606452288994308223897717054345065784812216685324839751561612894018413709649763377038561476437676184839523922238838876611038779272771141226063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb8d1769915a94e5 : q11EdgeS004G023082P00AtanPositive.hi = N3.frac (1880506144372187008075988801540125908042901450897117612830130423072652232528418285572220981581899652131316971041287045322440197745777036600986814883554364141488271965399184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P00AtanPositive_exact : atanP q11EdgeS004G023082P00AtanMagnitude = q11EdgeS004G023082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082P00AtanMagnitude q11EdgeS004G023082P00AtanReduced q11EdgeS004G023082P00AtanShifted q11EdgeS004G023082P00AtanPositive
    q11EdgeS004G023082P00AtanReduced_exact q11EdgeS004G023082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P00AtanMagnitude = N3.frac (652787976490928282751) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (1 : Int) * 293852636837500000000 < (652787976490928282751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358935339653428282750 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082P00AtanShifted.lo = N3.frac (692979742123423761929199372663400682201187980089407516035823093277861332016674945810729142988034973885242504142297762543077586787889081966391948187464485626126007089576118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_741722cf0de700b1
  have hBridge24 : q11EdgeS004G023082P00AtanShifted.hi = N3.frac (138595948424982763283050078238846846753881976530145095343161208141245942296557419195296297054867971878943054978469285066011861936487855975696800500691515535026893741710514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50c31dcd00a9e243
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (138595948424982763283050078238846846753881976530145095343161208141245942296557419195296297054867971878943054978469285066011861936487855975696800500691515535026893741710514059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (376101228874139390716349224602606452288994308223897717054345065784812216685324839751561612894018413709649763377038561476437676184839523922238838876611038779272771141226063989 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P00AtanShifted.hi) = N3.frac (376101228874139390716349224602606452288994308223897717054345065784812216685324839751561612894018413709649763377038561476437676184839523922238838876611038779272771141226063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (692979742123423761929199372663400682201187980089407516035823093277861332016674945810729142988034973885242504142297762543077586787889081966391948187464485626126007089576118857 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1880506144372187008075988801540125908042901450897117612830130423072652232528418285572220981581899652131316971041287045322440197745777036600986814883554364141488271965399184823 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P00AtanShifted.lo) = N3.frac (1880506144372187008075988801540125908042901450897117612830130423072652232528418285572220981581899652131316971041287045322440197745777036600986814883554364141488271965399184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082P00AtanPositive.lo = N3.frac (376101228874139390716349224602606452288994308223897717054345065784812216685324839751561612894018413709649763377038561476437676184839523922238838876611038779272771141226063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea596bcc37b5fb20
  have hBridge46 : q11EdgeS004G023082P00AtanPositive.hi = N3.frac (1880506144372187008075988801540125908042901450897117612830130423072652232528418285572220981581899652131316971041287045322440197745777036600986814883554364141488271965399184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb8d1769915a94e5
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (376101228874139390716349224602606452288994308223897717054345065784812216685324839751561612894018413709649763377038561476437676184839523922238838876611038779272771141226063989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (376101228874139390716349224602606452288994308223897717054345065784812216685324839751561612894018413709649763377038561476437676184839523922238838876611038779272771141226063989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P00AtanShifted.hi) = q11EdgeS004G023082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1880506144372187008075988801540125908042901450897117612830130423072652232528418285572220981581899652131316971041287045322440197745777036600986814883554364141488271965399184823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1880506144372187008075988801540125908042901450897117612830130423072652232528418285572220981581899652131316971041287045322440197745777036600986814883554364141488271965399184823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P00AtanShifted.lo) = q11EdgeS004G023082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082P00AtanValue_exact : atanI q11EdgeS004G023082P00AtanArgument = q11EdgeS004G023082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082P00AtanArgument q11EdgeS004G023082P00AtanMagnitude q11EdgeS004G023082P00AtanPositive q11EdgeS004G023082P00AtanValue
    q11EdgeS004G023082P00AtanMagnitude_exact q11EdgeS004G023082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P00AtanArgument = N3.frac (652787976490928282751) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (0 : Int) * 293852636837500000000 ≤ (652787976490928282751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 652787976490928282751 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P00AtanPositive.lo = N3.frac (376101228874139390716349224602606452288994308223897717054345065784812216685324839751561612894018413709649763377038561476437676184839523922238838876611038779272771141226063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea596bcc37b5fb20
  have hBridge10 : q11EdgeS004G023082P00AtanPositive.hi = N3.frac (1880506144372187008075988801540125908042901450897117612830130423072652232528418285572220981581899652131316971041287045322440197745777036600986814883554364141488271965399184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb8d1769915a94e5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1262038691049 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (376101228874139390716349224602606452288994308223897717054345065784812216685324839751561612894018413709649763377038561476437676184839523922238838876611038779272771141226063989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17070651852230800988645262329234235553937993693461831895337231398475317838998710456058644760530304531308911364172321397968352656977377082990765699052624603786796942925758464 rfl
  have hInt13 : (376101228874139390716349224602606452288994308223897717054345065784812216685324839751561612894018413709649763377038561476437676184839523922238838876611038779272771141226063989 : Int) * 1099511627776 < ((1262038691049 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 310595747998173000199675026323208439582947875115448953531940234547947675181109212487756691481292701599494845716996441710054294723265750761647419912643912996213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G023082P00AtanPositive.lo) = N3.frac (1262038691049) 1099511627776 := root129_rdn_cert (1262038691049 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1262038691051 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1880506144372187008075988801540125908042901450897117612830130423072652232528418285572220981581899652131316971041287045322440197745777036600986814883554364141488271965399184823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 85353502448846886696642357661557493642970905032703210068285993280198339381058848965337357713977180517400919555550336285891864087625389368233397190872283889444454360204443647 rfl
  have hInt17 : (1880506144372187008075988801540125908042901450897117612830130423072652232528418285572220981581899652131316971041287045322440197745777036600986814883554364141488271965399184823 : Int) * 1099511627776 ≤ (1262038691051 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1552978496803172119244959085600655882041458439011850717068101336451916625719480765753739323495137850136617865850293479254221372813590249854957530867610404110555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G023082P00AtanPositive.hi) = N3.frac (1262038691051) 1099511627776 := root129_rup_cert (1262038691051 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082P00AtanValue.lo = N3.frac (1262038691049) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G023082P00AtanValue.hi = N3.frac (1262038691051) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1262038691049 : Int) * 1099511627776 = (1262038691049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082P00AtanPositive.lo) = q11EdgeS004G023082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1262038691051 : Int) * 1099511627776 = (1262038691051 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082P00AtanPositive.hi) = q11EdgeS004G023082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082P00 : EV := ⟨⟨((372992540495 : Rat) / 1099511627776), ((372992540499 : Rat) / 1099511627776)⟩, ⟨((740069041147 : Rat) / 1099511627776), ((185017260287 : Rat) / 274877906944)⟩, ⟨((1262038691049 : Rat) / 1099511627776), ((1262038691051 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G023082P00AtU_exact : edge q11EdgeS004G023082P00U q11EdgeS004G023082Y = q11EdgeS004G023082P00 := by
  refine q11Edge082_exact q11EdgeS004G023082P00U q11EdgeS004G023082Y q11EdgeS004G023082P00LogArgument q11EdgeS004G023082P00AtanArgument q11EdgeS004G023082P00LogValue q11EdgeS004G023082P00AtanValue q11EdgeS004G023082P00
    q11EdgeS004G023082P00LogArgument_exact q11EdgeS004G023082P00AtanArgument_exact q11EdgeS004G023082P00LogValue_exact q11EdgeS004G023082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P00U = N3.frac (652787976490928282751) (365191213166096245000) := rfl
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
  have hInt18 : (0 : Int) * 365191213166096245000 ≤ (652787976490928282751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 652787976490928282751 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082P00LogValue.lo = N3.frac (740069041147) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G023082P00LogValue.hi = N3.frac (185017260287) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (740069041147 : Int) * (1099511627776 : Int) = (740069041147 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.lo) = N3.frac (740069041147) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (185017260287 : Int) * (274877906944 : Int) = (185017260287 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.hi) = N3.frac (185017260287) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082P00AtanValue.lo = N3.frac (1262038691049) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G023082P00AtanValue.hi = N3.frac (1262038691051) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((740069041147 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-359442586629 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.lo) - (1 : Rat)) = N3.frac (-359442586629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (401531985237746684995431301120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (652787976490928282751 : Int) * (-359442586629 : Int) * (401531985237746684995431301120000 : Int) = (-234639798790210104705352523936379 : Int) * 365191213166096245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.lo) - (1 : Rat))) = N3.frac (-234639798790210104705352523936379) (401531985237746684995431301120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (1262038691049 : Int) * (2509574907735916781221445632 : Int) = (2317833732223097868234609375 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082P00AtanValue.lo) = N3.frac (2317833732223097868234609375) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (401531985237746684995431301120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (401531985237746684995431301120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-234639798790210104705352523936379 : Int) * 2509574907735916781221445632 + (2317833732223097868234609375 : Int) * 401531985237746684995431301120000) * (401531985237746684995431301120000 : Int) = (136213598365485554212184976063621 : Int) * 401531985237746684995431301120000 * 2509574907735916781221445632 := rfl
  have hBridge57 : ((q11EdgeS004G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P00AtanValue.lo)) = N3.frac (136213598365485554212184976063621) (401531985237746684995431301120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((185017260287 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-89860646657 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.hi) - (1 : Rat)) = N3.frac (-89860646657) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (100382996309436671248857825280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (652787976490928282751 : Int) * (-89860646657 : Int) * (100382996309436671248857825280000 : Int) = (-58659949697389329182215398913407 : Int) * 365191213166096245000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.hi) - (1 : Rat))) = N3.frac (-58659949697389329182215398913407) (100382996309436671248857825280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (1262038691051 : Int) * (2509574907735916781221445632 : Int) = (2317833732226771026195078125 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082P00AtanValue.hi) = N3.frac (2317833732226771026195078125) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (100382996309436671248857825280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (100382996309436671248857825280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-58659949697389329182215398913407 : Int) * 2509574907735916781221445632 + (2317833732226771026195078125 : Int) * 100382996309436671248857825280000) * (100382996309436671248857825280000 : Int) = (34053399591681511865587726086593 : Int) * 100382996309436671248857825280000 * 2509574907735916781221445632 := rfl
  have hBridge77 : ((q11EdgeS004G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P00AtanValue.hi)) = N3.frac (34053399591681511865587726086593) (100382996309436671248857825280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (401531985237746684995431301120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (372992540495 : Int) * 401531985237746684995431301120000 ≤ (136213598365485554212184976063621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233342082742577852331383792336896 rfl
  have hInt80 : (136213598365485554212184976063621 : Int) * 1099511627776 < ((372992540495 : Int)+1) * 401531985237746684995431301120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168189902495168832664047508783103 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P00AtanValue.lo))) = N3.frac (372992540495) 1099511627776 := root129_rdn_cert (372992540495 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (100382996309436671248857825280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((372992540499 : Int)-1) * 100382996309436671248857825280000 < (34053399591681511865587726086593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98170719941104596401679570567167 rfl
  have hInt84 : (34053399591681511865587726086593 : Int) * 1099511627776 ≤ (372992540499 : Int) * 100382996309436671248857825280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212276368332074847178254712832 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P00AtanValue.hi))) = N3.frac (372992540499) 1099511627776 := root129_rup_cert (372992540499 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082P00.g.lo = N3.frac (372992540495) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (372992540495 : Int) * 1099511627776 = (372992540495 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P00AtanValue.lo))) = q11EdgeS004G023082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082P00.g.hi = N3.frac (372992540499) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (372992540499 : Int) * 1099511627776 = (372992540499 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P00AtanValue.hi))) = q11EdgeS004G023082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082P00.l.lo = N3.frac (740069041147) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (740069041147 : Int) * 1099511627776 = (740069041147 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.lo) = q11EdgeS004G023082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082P00.l.hi = N3.frac (185017260287) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (185017260287 : Int) * 274877906944 = (185017260287 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P00LogValue.hi) = q11EdgeS004G023082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082P00.a.lo = N3.frac (1262038691049) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1262038691049 : Int) * 1099511627776 = (1262038691049 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G023082P00AtanValue.lo = q11EdgeS004G023082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082P00.a.hi = N3.frac (1262038691051) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1262038691051 : Int) * 1099511627776 = (1262038691051 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G023082P00AtanValue.hi = q11EdgeS004G023082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082P00_exact : edge (q11EdgeS004G023082X - pinnedEdge 0) q11EdgeS004G023082Y = q11EdgeS004G023082P00 := by
  rw [q11EdgeS004G023082P00U_exact]
  exact q11EdgeS004G023082P00AtU_exact

end Li2Lean.P0.Q11Data
end
