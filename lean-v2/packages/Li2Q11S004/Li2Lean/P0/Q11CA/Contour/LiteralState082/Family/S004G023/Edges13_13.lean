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
def q11EdgeS004G023082F04U : Rat := ((2387446239029885446501 : Rat) / 365191213166096245000)
def q11EdgeS004G023082F04LogArgument : Rat := ((5786248916434296576701595709390564133143001 : Rat) / 133364622173725147400178332603100025000000)
def q11EdgeS004G023082F04AtanArgument : Rat := ((2387446239029885446501 : Rat) / 293852636837500000000)
theorem q11EdgeS004G023082F04U_exact : q11EdgeS004G023082X + frequencyEdge 4 = q11EdgeS004G023082F04U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 2 + (9 : Int) * 365191213166096245000) * (365191213166096245000 : Int) = (2387446239029885446501 : Int) * 365191213166096245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G023082X + frequencyEdge 4) = N3.frac (2387446239029885446501) (365191213166096245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082F04U = N3.frac (2387446239029885446501) (365191213166096245000) := rfl
  have hInt9 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2387446239029885446501 : Int) * 365191213166096245000 = (2387446239029885446501 : Int) * 365191213166096245000 := rfl
  have hBridge12 : (q11EdgeS004G023082X + frequencyEdge 4) = q11EdgeS004G023082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082F04LogArgument_exact : q11EdgeS004G023082F04U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082F04LogArgument := by
  have hBridge1 : q11EdgeS004G023082F04U = N3.frac (2387446239029885446501) (365191213166096245000) := rfl
  have hInt2 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387446239029885446501 : Int) * (2387446239029885446501 : Int) * (133364622173725147400178332603100025000000 : Int) = (5699899544257944914700189459390564133143001 : Int) * 365191213166096245000 * 365191213166096245000 := rfl
  have hBridge6 : (q11EdgeS004G023082F04U * q11EdgeS004G023082F04U) = N3.frac (5699899544257944914700189459390564133143001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04U ^ 2) = (q11EdgeS004G023082F04U * q11EdgeS004G023082F04U) := pow_two q11EdgeS004G023082F04U
  have hBridge8 : (q11EdgeS004G023082F04U ^ 2) = N3.frac (5699899544257944914700189459390564133143001) (133364622173725147400178332603100025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5699899544257944914700189459390564133143001 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 133364622173725147400178332603100025000000) * (133364622173725147400178332603100025000000 : Int) = (5786248916434296576701595709390564133143001 : Int) * 133364622173725147400178332603100025000000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082F04U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (5786248916434296576701595709390564133143001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082F04LogArgument = N3.frac (5786248916434296576701595709390564133143001) (133364622173725147400178332603100025000000) := rfl
  have hInt23 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5786248916434296576701595709390564133143001 : Int) * 133364622173725147400178332603100025000000 = (5786248916434296576701595709390564133143001 : Int) * 133364622173725147400178332603100025000000 := rfl
  have hBridge26 : ((q11EdgeS004G023082F04U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082F04AtanArgument_exact : q11EdgeS004G023082F04U / q11EdgeS004G023082Y = q11EdgeS004G023082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G023082F04U = N3.frac (2387446239029885446501) (365191213166096245000) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2387446239029885446501 : Int) * 73038242633219249 * (293852636837500000000 : Int) = (2387446239029885446501 : Int) * 365191213166096245000 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082F04U / q11EdgeS004G023082Y) = N3.frac (2387446239029885446501) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082F04AtanArgument = N3.frac (2387446239029885446501) (293852636837500000000) := rfl
  have hInt10 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2387446239029885446501 : Int) * 293852636837500000000 = (2387446239029885446501 : Int) * 293852636837500000000 := rfl
  have hBridge13 : (q11EdgeS004G023082F04U / q11EdgeS004G023082Y) = q11EdgeS004G023082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082F04LogK : Int := 6
def q11EdgeS004G023082F04LogDown : Rat := ((186344395219 : Rat) / 274877906944)
def q11EdgeS004G023082F04LogUp : Rat := ((745377580877 : Rat) / 1099511627776)
def q11EdgeS004G023082F04LogY : Rat := ((-88533511725 : Rat) / 461222302163)
theorem q11EdgeS004G023082F04LogK_exact : logRed q11EdgeS004G023082F04LogArgument = q11EdgeS004G023082F04LogK := by
  have hBridge1 : q11EdgeS004G023082F04LogArgument = N3.frac (5786248916434296576701595709390564133143001) (133364622173725147400178332603100025000000) := rfl
  have hInt2 : (133364622173725147400178332603100025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-31196708860417127578710303669231959142999 : Int) * 5786248916434296576701595709390564133143001 + (1353521795343626064618218225936188831069771 : Int) * 133364622173725147400178332603100025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082F04LogArgument.num = (5786248916434296576701595709390564133143001 : Int) ∧ q11EdgeS004G023082F04LogArgument.den = (133364622173725147400178332603100025000000 : Nat) := N3.canonical hInt2 (-31196708860417127578710303669231959142999) (1353521795343626064618218225936188831069771) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5786248916434296576701595709390564133143001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5786248916434296576701595709390564133143001 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5786248916434296576701595709390564133143001 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 133364622173725147400178332603100025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (133364622173725147400178332603100025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 133364622173725147400178332603100025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8535335819118409433611413286598401600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5786248916434296576701595709390564133143001 : Int) * 1 * (8535335819118409433611413286598401600000000 : Int) = (5786248916434296576701595709390564133143001 : Int) * 133364622173725147400178332603100025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082F04LogArgument / pow2z (6 : Int)) = N3.frac (5786248916434296576701595709390564133143001) (8535335819118409433611413286598401600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8535335819118409433611413286598401600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8535335819118409433611413286598401599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5786248916434296576701595709390564133143001 : Int) * 3 ≤ (4 : Int) * 8535335819118409433611413286598401600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16782596527170748004340866018221914000570997 rfl
  have hBridge42 : (q11EdgeS004G023082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (8535335819118409433611413286598401600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8535335819118409433611413286598401599999999 rfl
  have hInt45 : (2 : Int) * 8535335819118409433611413286598401600000000 ≤ (5786248916434296576701595709390564133143001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288075111066070862881960554974889199429003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 136 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G023082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5786248916434296576701595709390564133143001 : Int) - (Nat.log2 133364622173725147400178332603100025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G023082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS004G023082F04LogDown_exact : rdn (q11EdgeS004G023082F04LogArgument / pow2z q11EdgeS004G023082F04LogK) = q11EdgeS004G023082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G023082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G023082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F04LogArgument = N3.frac (5786248916434296576701595709390564133143001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8535335819118409433611413286598401600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5786248916434296576701595709390564133143001 : Int) * 1 * (8535335819118409433611413286598401600000000 : Int) = (5786248916434296576701595709390564133143001 : Int) * 133364622173725147400178332603100025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F04LogArgument / pow2z q11EdgeS004G023082F04LogK) = N3.frac (5786248916434296576701595709390564133143001) (8535335819118409433611413286598401600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8535335819118409433611413286598401600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (745377580876 : Int) * 8535335819118409433611413286598401600000000 ≤ (5786248916434296576701595709390564133143001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7037692180543375660515563430655618891595776 rfl
  have hInt18 : (5786248916434296576701595709390564133143001 : Int) * 1099511627776 < ((745377580876 : Int)+1) * 8535335819118409433611413286598401600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1497643638575033773095849855942782708404223 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082F04LogArgument / pow2z q11EdgeS004G023082F04LogK)) = N3.frac (745377580876) 1099511627776 := root129_rdn_cert (745377580876 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082F04LogDown = N3.frac (186344395219) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (745377580876 : Int) * 274877906944 = (186344395219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082F04LogArgument / pow2z q11EdgeS004G023082F04LogK)) = q11EdgeS004G023082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082F04LogUp_exact : rup (q11EdgeS004G023082F04LogArgument / pow2z q11EdgeS004G023082F04LogK) = q11EdgeS004G023082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G023082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G023082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F04LogArgument = N3.frac (5786248916434296576701595709390564133143001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8535335819118409433611413286598401600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5786248916434296576701595709390564133143001 : Int) * 1 * (8535335819118409433611413286598401600000000 : Int) = (5786248916434296576701595709390564133143001 : Int) * 133364622173725147400178332603100025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F04LogArgument / pow2z q11EdgeS004G023082F04LogK) = N3.frac (5786248916434296576701595709390564133143001) (8535335819118409433611413286598401600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8535335819118409433611413286598401600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((745377580877 : Int)-1) * 8535335819118409433611413286598401600000000 < (5786248916434296576701595709390564133143001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7037692180543375660515563430655618891595775 rfl
  have hInt18 : (5786248916434296576701595709390564133143001 : Int) * 1099511627776 ≤ (745377580877 : Int) * 8535335819118409433611413286598401600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1497643638575033773095849855942782708404224 rfl
  have hBridge19 : (rup (q11EdgeS004G023082F04LogArgument / pow2z q11EdgeS004G023082F04LogK)) = N3.frac (745377580877) 1099511627776 := root129_rup_cert (745377580877 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082F04LogUp = N3.frac (745377580877) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (745377580877 : Int) * 1099511627776 = (745377580877 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082F04LogArgument / pow2z q11EdgeS004G023082F04LogK)) = q11EdgeS004G023082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082F04LogY_exact : logCoordinate q11EdgeS004G023082F04LogDown = q11EdgeS004G023082F04LogY := by
  have hBridge1 : q11EdgeS004G023082F04LogDown = N3.frac (186344395219) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186344395219 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-88533511725 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082F04LogDown - (1 : Rat)) = N3.frac (-88533511725) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((186344395219 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (461222302163 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082F04LogDown + (1 : Rat)) = N3.frac (461222302163) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-88533511725 : Int) * 274877906944 * (461222302163 : Int) = (-88533511725 : Int) * 274877906944 * (461222302163 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082F04LogDown - (1 : Rat)) / (q11EdgeS004G023082F04LogDown + (1 : Rat))) = N3.frac (-88533511725) (461222302163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082F04LogDown = ((q11EdgeS004G023082F04LogDown - (1 : Rat)) / (q11EdgeS004G023082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082F04LogDown = N3.frac (-88533511725) (461222302163) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt23 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-88533511725 : Int) * 461222302163 = (-88533511725 : Int) * 461222302163 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082F04LogDown = q11EdgeS004G023082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082F04LogH0 : Rat := ((4851956284207458223333286401744899981453911639808375853860012995497465796604426328704173802573274054344135460478572964 : Rat) / 4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339)
def q11EdgeS004G023082F04LogH1 : Rat := ((23037017176572906311221157260512814264383204414409787388328005387439847927183310704069344048331 : Rat) / 67576599434957060912864534016852560264050673699861528386699089130484103632388446655217650972993)
def q11EdgeS004G023082F04LogH2 : Rat := ((108759060458872216823528482123220911212597843885782204772890006841912224 : Rat) / 529449429617899151201880168542654168412804852761395755330306431312170495)
def q11EdgeS004G023082F04LogH3 : Rat := ((73210197968272655958491886125494084588326867553 : Rat) / 497775918054341552816492708504852164906443165371)
def q11EdgeS004G023082F04LogH4 : Rat := ((2410529776423160831544884 : Rat) / 21059875189241229773378331)
def q11EdgeS004G023082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082F04LogP1 : Rat := ((7838182698360712475625 : Rat) / 212726012012537674478569)
def q11EdgeS004G023082F04LogP2 : Rat := ((61437108012881219774923356962571516219140625 : Rat) / 45252356186758322983317518954986560446040287761)
def q11EdgeS004G023082F04LogP3 : Rat := ((481555277063883869295506619994188201401099175385422304853759765625 : Rat) / 9626353265779984567306912155320984880232815504752650096914662387494009)
def q11EdgeS004G023082F04LogP4 : Rat := ((3774518240986433781133329769753992938364514663927641168477442958290303294897613525390625 : Rat) / 2047775740453244270086804061116744250425777990904894799596942094863154655526922625915686393121)
def q11EdgeS004G023082F04LogP5 : Rat := ((29585363571146775534999921103646803965350393295991153853789350730701157108693484935142193172054386138916015625 : Rat) / 435615166762640071676330098980454228928334602080362486826151382566170966340056297922755729099113225097031062023523849)
def q11EdgeS004G023082F04LogP6 : Rat := ((231895484868073957752940119249435448919683365114093661984192083128736083047273596076684084851234209609546247338280737400054931640625 : Rat) / 92666677197592974197897388092121650827933940335364243824737189766240451446874788120138182496803500065022012688977589429645968671523010892081)
theorem q11EdgeS004G023082F04LogH6_exact : hsum (q11EdgeS004G023082F04LogY ^ 2) 6 0 = q11EdgeS004G023082F04LogH6 := by
  have hBridge1 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt2 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge6 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge8 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082F04LogH5_exact : hsum (q11EdgeS004G023082F04LogY ^ 2) 5 1 = q11EdgeS004G023082F04LogH5 := by
  have hBridge1 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt2 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge6 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge8 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7838182698360712475625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 212726012012537674478569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH6)) = q11EdgeS004G023082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F04LogY ^ 2) 5 0 q11EdgeS004G023082F04LogH6 q11EdgeS004G023082F04LogH5 q11EdgeS004G023082F04LogH6_exact hBridge32
theorem q11EdgeS004G023082F04LogH4_exact : hsum (q11EdgeS004G023082F04LogY ^ 2) 4 2 = q11EdgeS004G023082F04LogH4 := by
  have hBridge1 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt2 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge6 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge8 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F04LogH4 = N3.frac (2410529776423160831544884) (21059875189241229773378331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2339986132137914419264259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7838182698360712475625 : Int) * (1 : Int) * (2339986132137914419264259 : Int) = (7838182698360712475625 : Int) * 212726012012537674478569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH5) = N3.frac (7838182698360712475625) (2339986132137914419264259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2339986132137914419264259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21059875189241229773378331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2339986132137914419264259 + (7838182698360712475625 : Int) * 9) * (21059875189241229773378331 : Int) = (2410529776423160831544884 : Int) * 9 * 2339986132137914419264259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH5)) = N3.frac (2410529776423160831544884) (21059875189241229773378331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21059875189241229773378331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21059875189241229773378331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2410529776423160831544884 : Int) * 21059875189241229773378331 = (2410529776423160831544884 : Int) * 21059875189241229773378331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH5)) = q11EdgeS004G023082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F04LogY ^ 2) 4 1 q11EdgeS004G023082F04LogH5 q11EdgeS004G023082F04LogH4 q11EdgeS004G023082F04LogH5_exact hBridge32
theorem q11EdgeS004G023082F04LogH3_exact : hsum (q11EdgeS004G023082F04LogY ^ 2) 3 3 = q11EdgeS004G023082F04LogH3 := by
  have hBridge1 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt2 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge6 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge8 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F04LogH3 = N3.frac (73210197968272655958491886125494084588326867553) (497775918054341552816492708504852164906443165371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F04LogH4 = N3.frac (2410529776423160831544884) (21059875189241229773378331) := rfl
  have hInt19 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21059875189241229773378331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (497775918054341552816492708504852164906443165371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7838182698360712475625 : Int) * (2410529776423160831544884 : Int) * (497775918054341552816492708504852164906443165371 : Int) = (2099352531938148413278642053372346744549272500 : Int) * 212726012012537674478569 * 21059875189241229773378331 := rfl
  have hBridge23 : ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH4) = N3.frac (2099352531938148413278642053372346744549272500) (497775918054341552816492708504852164906443165371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (497775918054341552816492708504852164906443165371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (497775918054341552816492708504852164906443165371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 497775918054341552816492708504852164906443165371 + (2099352531938148413278642053372346744549272500 : Int) * 7) * (497775918054341552816492708504852164906443165371 : Int) = (73210197968272655958491886125494084588326867553 : Int) * 7 * 497775918054341552816492708504852164906443165371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH4)) = N3.frac (73210197968272655958491886125494084588326867553) (497775918054341552816492708504852164906443165371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (497775918054341552816492708504852164906443165371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (497775918054341552816492708504852164906443165371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73210197968272655958491886125494084588326867553 : Int) * 497775918054341552816492708504852164906443165371 = (73210197968272655958491886125494084588326867553 : Int) * 497775918054341552816492708504852164906443165371 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH4)) = q11EdgeS004G023082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F04LogY ^ 2) 3 2 q11EdgeS004G023082F04LogH4 q11EdgeS004G023082F04LogH3 q11EdgeS004G023082F04LogH4_exact hBridge32
theorem q11EdgeS004G023082F04LogH2_exact : hsum (q11EdgeS004G023082F04LogY ^ 2) 2 4 = q11EdgeS004G023082F04LogH2 := by
  have hBridge1 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt2 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge6 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge8 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F04LogH2 = N3.frac (108759060458872216823528482123220911212597843885782204772890006841912224) (529449429617899151201880168542654168412804852761395755330306431312170495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F04LogH3 = N3.frac (73210197968272655958491886125494084588326867553) (497775918054341552816492708504852164906443165371) := rfl
  have hInt19 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (497775918054341552816492708504852164906443165371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105889885923579830240376033708530833682560970552279151066061286262434099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7838182698360712475625 : Int) * (73210197968272655958491886125494084588326867553 : Int) * (105889885923579830240376033708530833682560970552279151066061286262434099 : Int) = (573834907058477316630489682938015506007374666700610741365744115895625 : Int) * 212726012012537674478569 * 497775918054341552816492708504852164906443165371 := rfl
  have hBridge23 : ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH3) = N3.frac (573834907058477316630489682938015506007374666700610741365744115895625) (105889885923579830240376033708530833682560970552279151066061286262434099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105889885923579830240376033708530833682560970552279151066061286262434099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (529449429617899151201880168542654168412804852761395755330306431312170495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 105889885923579830240376033708530833682560970552279151066061286262434099 + (573834907058477316630489682938015506007374666700610741365744115895625 : Int) * 5) * (529449429617899151201880168542654168412804852761395755330306431312170495 : Int) = (108759060458872216823528482123220911212597843885782204772890006841912224 : Int) * 5 * 105889885923579830240376033708530833682560970552279151066061286262434099 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH3)) = N3.frac (108759060458872216823528482123220911212597843885782204772890006841912224) (529449429617899151201880168542654168412804852761395755330306431312170495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (529449429617899151201880168542654168412804852761395755330306431312170495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (529449429617899151201880168542654168412804852761395755330306431312170495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108759060458872216823528482123220911212597843885782204772890006841912224 : Int) * 529449429617899151201880168542654168412804852761395755330306431312170495 = (108759060458872216823528482123220911212597843885782204772890006841912224 : Int) * 529449429617899151201880168542654168412804852761395755330306431312170495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH3)) = q11EdgeS004G023082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F04LogY ^ 2) 2 3 q11EdgeS004G023082F04LogH3 q11EdgeS004G023082F04LogH2 q11EdgeS004G023082F04LogH3_exact hBridge32
theorem q11EdgeS004G023082F04LogH1_exact : hsum (q11EdgeS004G023082F04LogY ^ 2) 1 5 = q11EdgeS004G023082F04LogH1 := by
  have hBridge1 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt2 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge6 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge8 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F04LogH1 = N3.frac (23037017176572906311221157260512814264383204414409787388328005387439847927183310704069344048331) (67576599434957060912864534016852560264050673699861528386699089130484103632388446655217650972993) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F04LogH2 = N3.frac (108759060458872216823528482123220911212597843885782204772890006841912224) (529449429617899151201880168542654168412804852761395755330306431312170495) := rfl
  have hInt19 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (529449429617899151201880168542654168412804852761395755330306431312170495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22525533144985686970954844672284186754683557899953842795566363043494701210796148885072550324331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7838182698360712475625 : Int) * (108759060458872216823528482123220911212597843885782204772890006841912224 : Int) * (22525533144985686970954844672284186754683557899953842795566363043494701210796148885072550324331 : Int) = (170494677195739780088770862742875836566548838151981530920547447981715572129053939665597908000 : Int) * 212726012012537674478569 * 529449429617899151201880168542654168412804852761395755330306431312170495 := rfl
  have hBridge23 : ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH2) = N3.frac (170494677195739780088770862742875836566548838151981530920547447981715572129053939665597908000) (22525533144985686970954844672284186754683557899953842795566363043494701210796148885072550324331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22525533144985686970954844672284186754683557899953842795566363043494701210796148885072550324331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67576599434957060912864534016852560264050673699861528386699089130484103632388446655217650972993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22525533144985686970954844672284186754683557899953842795566363043494701210796148885072550324331 + (170494677195739780088770862742875836566548838151981530920547447981715572129053939665597908000 : Int) * 3) * (67576599434957060912864534016852560264050673699861528386699089130484103632388446655217650972993 : Int) = (23037017176572906311221157260512814264383204414409787388328005387439847927183310704069344048331 : Int) * 3 * 22525533144985686970954844672284186754683557899953842795566363043494701210796148885072550324331 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH2)) = N3.frac (23037017176572906311221157260512814264383204414409787388328005387439847927183310704069344048331) (67576599434957060912864534016852560264050673699861528386699089130484103632388446655217650972993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67576599434957060912864534016852560264050673699861528386699089130484103632388446655217650972993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67576599434957060912864534016852560264050673699861528386699089130484103632388446655217650972993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23037017176572906311221157260512814264383204414409787388328005387439847927183310704069344048331 : Int) * 67576599434957060912864534016852560264050673699861528386699089130484103632388446655217650972993 = (23037017176572906311221157260512814264383204414409787388328005387439847927183310704069344048331 : Int) * 67576599434957060912864534016852560264050673699861528386699089130484103632388446655217650972993 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH2)) = q11EdgeS004G023082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F04LogY ^ 2) 1 4 q11EdgeS004G023082F04LogH2 q11EdgeS004G023082F04LogH1 q11EdgeS004G023082F04LogH2_exact hBridge32
theorem q11EdgeS004G023082F04LogH0_exact : hsum (q11EdgeS004G023082F04LogY ^ 2) 0 6 = q11EdgeS004G023082F04LogH0 := by
  have hBridge1 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt2 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge6 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge8 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F04LogH0 = N3.frac (4851956284207458223333286401744899981453911639808375853860012995497465796604426328704173802573274054344135460478572964) (4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F04LogH1 = N3.frac (23037017176572906311221157260512814264383204414409787388328005387439847927183310704069344048331) (67576599434957060912864534016852560264050673699861528386699089130484103632388446655217650972993) := rfl
  have hInt19 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67576599434957060912864534016852560264050673699861528386699089130484103632388446655217650972993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7838182698360712475625 : Int) * (23037017176572906311221157260512814264383204414409787388328005387439847927183310704069344048331 : Int) * (4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339 : Int) = (60189449818417434893655312959903463242231016924388498772347787269585166863807051553860782483028578276793778219810625 : Int) * 212726012012537674478569 * 67576599434957060912864534016852560264050673699861528386699089130484103632388446655217650972993 := rfl
  have hBridge23 : ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH1) = N3.frac (60189449818417434893655312959903463242231016924388498772347787269585166863807051553860782483028578276793778219810625) (4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339 + (60189449818417434893655312959903463242231016924388498772347787269585166863807051553860782483028578276793778219810625 : Int) * 1) * (4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339 : Int) = (4851956284207458223333286401744899981453911639808375853860012995497465796604426328704173802573274054344135460478572964 : Int) * 1 * 4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH1)) = N3.frac (4851956284207458223333286401744899981453911639808375853860012995497465796604426328704173802573274054344135460478572964) (4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4851956284207458223333286401744899981453911639808375853860012995497465796604426328704173802573274054344135460478572964 : Int) * 4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339 = (4851956284207458223333286401744899981453911639808375853860012995497465796604426328704173802573274054344135460478572964 : Int) * 4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082F04LogY ^ 2) * q11EdgeS004G023082F04LogH1)) = q11EdgeS004G023082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F04LogY ^ 2) 0 5 q11EdgeS004G023082F04LogH1 q11EdgeS004G023082F04LogH0 q11EdgeS004G023082F04LogH1_exact hBridge32
theorem q11EdgeS004G023082F04LogP0_exact : (q11EdgeS004G023082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082F04LogP0 := by
  have hBridge1 : q11EdgeS004G023082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082F04LogP1_exact : (q11EdgeS004G023082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082F04LogP1 := by
  have hBridge1 : q11EdgeS004G023082F04LogP1 = N3.frac (7838182698360712475625) (212726012012537674478569) := rfl
  have hBridge2 : q11EdgeS004G023082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt4 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge8 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge10 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7838182698360712475625 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 1 * 212726012012537674478569 := rfl
  have hBridge15 : (q11EdgeS004G023082F04LogP0 * (q11EdgeS004G023082F04LogY ^ 2)) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7838182698360712475625 : Int) * 212726012012537674478569 = (7838182698360712475625 : Int) * 212726012012537674478569 := rfl
  have hBridge19 : (q11EdgeS004G023082F04LogP0 * (q11EdgeS004G023082F04LogY ^ 2)) = q11EdgeS004G023082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F04LogY ^ 2) 0 q11EdgeS004G023082F04LogP0 q11EdgeS004G023082F04LogP1 q11EdgeS004G023082F04LogP0_exact hBridge19
theorem q11EdgeS004G023082F04LogP2_exact : (q11EdgeS004G023082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082F04LogP2 := by
  have hBridge1 : q11EdgeS004G023082F04LogP2 = N3.frac (61437108012881219774923356962571516219140625) (45252356186758322983317518954986560446040287761) := rfl
  have hBridge2 : q11EdgeS004G023082F04LogP1 = N3.frac (7838182698360712475625) (212726012012537674478569) := rfl
  have hBridge3 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt4 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge8 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge10 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge9.trans hBridge8
  have hInt11 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45252356186758322983317518954986560446040287761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7838182698360712475625 : Int) * (7838182698360712475625 : Int) * (45252356186758322983317518954986560446040287761 : Int) = (61437108012881219774923356962571516219140625 : Int) * 212726012012537674478569 * 212726012012537674478569 := rfl
  have hBridge15 : (q11EdgeS004G023082F04LogP1 * (q11EdgeS004G023082F04LogY ^ 2)) = N3.frac (61437108012881219774923356962571516219140625) (45252356186758322983317518954986560446040287761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45252356186758322983317518954986560446040287761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45252356186758322983317518954986560446040287761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61437108012881219774923356962571516219140625 : Int) * 45252356186758322983317518954986560446040287761 = (61437108012881219774923356962571516219140625 : Int) * 45252356186758322983317518954986560446040287761 := rfl
  have hBridge19 : (q11EdgeS004G023082F04LogP1 * (q11EdgeS004G023082F04LogY ^ 2)) = q11EdgeS004G023082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F04LogY ^ 2) 1 q11EdgeS004G023082F04LogP1 q11EdgeS004G023082F04LogP2 q11EdgeS004G023082F04LogP1_exact hBridge19
theorem q11EdgeS004G023082F04LogP3_exact : (q11EdgeS004G023082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082F04LogP3 := by
  have hBridge1 : q11EdgeS004G023082F04LogP3 = N3.frac (481555277063883869295506619994188201401099175385422304853759765625) (9626353265779984567306912155320984880232815504752650096914662387494009) := rfl
  have hBridge2 : q11EdgeS004G023082F04LogP2 = N3.frac (61437108012881219774923356962571516219140625) (45252356186758322983317518954986560446040287761) := rfl
  have hBridge3 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt4 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge8 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge10 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge9.trans hBridge8
  have hInt11 : (45252356186758322983317518954986560446040287761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9626353265779984567306912155320984880232815504752650096914662387494009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61437108012881219774923356962571516219140625 : Int) * (7838182698360712475625 : Int) * (9626353265779984567306912155320984880232815504752650096914662387494009 : Int) = (481555277063883869295506619994188201401099175385422304853759765625 : Int) * 45252356186758322983317518954986560446040287761 * 212726012012537674478569 := rfl
  have hBridge15 : (q11EdgeS004G023082F04LogP2 * (q11EdgeS004G023082F04LogY ^ 2)) = N3.frac (481555277063883869295506619994188201401099175385422304853759765625) (9626353265779984567306912155320984880232815504752650096914662387494009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9626353265779984567306912155320984880232815504752650096914662387494009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9626353265779984567306912155320984880232815504752650096914662387494009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (481555277063883869295506619994188201401099175385422304853759765625 : Int) * 9626353265779984567306912155320984880232815504752650096914662387494009 = (481555277063883869295506619994188201401099175385422304853759765625 : Int) * 9626353265779984567306912155320984880232815504752650096914662387494009 := rfl
  have hBridge19 : (q11EdgeS004G023082F04LogP2 * (q11EdgeS004G023082F04LogY ^ 2)) = q11EdgeS004G023082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F04LogY ^ 2) 2 q11EdgeS004G023082F04LogP2 q11EdgeS004G023082F04LogP3 q11EdgeS004G023082F04LogP2_exact hBridge19
theorem q11EdgeS004G023082F04LogP4_exact : (q11EdgeS004G023082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082F04LogP4 := by
  have hBridge1 : q11EdgeS004G023082F04LogP4 = N3.frac (3774518240986433781133329769753992938364514663927641168477442958290303294897613525390625) (2047775740453244270086804061116744250425777990904894799596942094863154655526922625915686393121) := rfl
  have hBridge2 : q11EdgeS004G023082F04LogP3 = N3.frac (481555277063883869295506619994188201401099175385422304853759765625) (9626353265779984567306912155320984880232815504752650096914662387494009) := rfl
  have hBridge3 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt4 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge8 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge10 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge9.trans hBridge8
  have hInt11 : (9626353265779984567306912155320984880232815504752650096914662387494009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2047775740453244270086804061116744250425777990904894799596942094863154655526922625915686393121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481555277063883869295506619994188201401099175385422304853759765625 : Int) * (7838182698360712475625 : Int) * (2047775740453244270086804061116744250425777990904894799596942094863154655526922625915686393121 : Int) = (3774518240986433781133329769753992938364514663927641168477442958290303294897613525390625 : Int) * 9626353265779984567306912155320984880232815504752650096914662387494009 * 212726012012537674478569 := rfl
  have hBridge15 : (q11EdgeS004G023082F04LogP3 * (q11EdgeS004G023082F04LogY ^ 2)) = N3.frac (3774518240986433781133329769753992938364514663927641168477442958290303294897613525390625) (2047775740453244270086804061116744250425777990904894799596942094863154655526922625915686393121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2047775740453244270086804061116744250425777990904894799596942094863154655526922625915686393121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2047775740453244270086804061116744250425777990904894799596942094863154655526922625915686393121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3774518240986433781133329769753992938364514663927641168477442958290303294897613525390625 : Int) * 2047775740453244270086804061116744250425777990904894799596942094863154655526922625915686393121 = (3774518240986433781133329769753992938364514663927641168477442958290303294897613525390625 : Int) * 2047775740453244270086804061116744250425777990904894799596942094863154655526922625915686393121 := rfl
  have hBridge19 : (q11EdgeS004G023082F04LogP3 * (q11EdgeS004G023082F04LogY ^ 2)) = q11EdgeS004G023082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F04LogY ^ 2) 3 q11EdgeS004G023082F04LogP3 q11EdgeS004G023082F04LogP4 q11EdgeS004G023082F04LogP3_exact hBridge19
theorem q11EdgeS004G023082F04LogP5_exact : (q11EdgeS004G023082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082F04LogP5 := by
  have hBridge1 : q11EdgeS004G023082F04LogP5 = N3.frac (29585363571146775534999921103646803965350393295991153853789350730701157108693484935142193172054386138916015625) (435615166762640071676330098980454228928334602080362486826151382566170966340056297922755729099113225097031062023523849) := rfl
  have hBridge2 : q11EdgeS004G023082F04LogP4 = N3.frac (3774518240986433781133329769753992938364514663927641168477442958290303294897613525390625) (2047775740453244270086804061116744250425777990904894799596942094863154655526922625915686393121) := rfl
  have hBridge3 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt4 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge8 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge10 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge9.trans hBridge8
  have hInt11 : (2047775740453244270086804061116744250425777990904894799596942094863154655526922625915686393121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (435615166762640071676330098980454228928334602080362486826151382566170966340056297922755729099113225097031062023523849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3774518240986433781133329769753992938364514663927641168477442958290303294897613525390625 : Int) * (7838182698360712475625 : Int) * (435615166762640071676330098980454228928334602080362486826151382566170966340056297922755729099113225097031062023523849 : Int) = (29585363571146775534999921103646803965350393295991153853789350730701157108693484935142193172054386138916015625 : Int) * 2047775740453244270086804061116744250425777990904894799596942094863154655526922625915686393121 * 212726012012537674478569 := rfl
  have hBridge15 : (q11EdgeS004G023082F04LogP4 * (q11EdgeS004G023082F04LogY ^ 2)) = N3.frac (29585363571146775534999921103646803965350393295991153853789350730701157108693484935142193172054386138916015625) (435615166762640071676330098980454228928334602080362486826151382566170966340056297922755729099113225097031062023523849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (435615166762640071676330098980454228928334602080362486826151382566170966340056297922755729099113225097031062023523849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (435615166762640071676330098980454228928334602080362486826151382566170966340056297922755729099113225097031062023523849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29585363571146775534999921103646803965350393295991153853789350730701157108693484935142193172054386138916015625 : Int) * 435615166762640071676330098980454228928334602080362486826151382566170966340056297922755729099113225097031062023523849 = (29585363571146775534999921103646803965350393295991153853789350730701157108693484935142193172054386138916015625 : Int) * 435615166762640071676330098980454228928334602080362486826151382566170966340056297922755729099113225097031062023523849 := rfl
  have hBridge19 : (q11EdgeS004G023082F04LogP4 * (q11EdgeS004G023082F04LogY ^ 2)) = q11EdgeS004G023082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F04LogY ^ 2) 4 q11EdgeS004G023082F04LogP4 q11EdgeS004G023082F04LogP5 q11EdgeS004G023082F04LogP4_exact hBridge19
theorem q11EdgeS004G023082F04LogP6_exact : (q11EdgeS004G023082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082F04LogP6 := by
  have hBridge1 : q11EdgeS004G023082F04LogP6 = N3.frac (231895484868073957752940119249435448919683365114093661984192083128736083047273596076684084851234209609546247338280737400054931640625) (92666677197592974197897388092121650827933940335364243824737189766240451446874788120138182496803500065022012688977589429645968671523010892081) := rfl
  have hBridge2 : q11EdgeS004G023082F04LogP5 = N3.frac (29585363571146775534999921103646803965350393295991153853789350730701157108693484935142193172054386138916015625) (435615166762640071676330098980454228928334602080362486826151382566170966340056297922755729099113225097031062023523849) := rfl
  have hBridge3 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hInt4 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge8 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge10 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge9.trans hBridge8
  have hInt11 : (435615166762640071676330098980454228928334602080362486826151382566170966340056297922755729099113225097031062023523849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92666677197592974197897388092121650827933940335364243824737189766240451446874788120138182496803500065022012688977589429645968671523010892081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29585363571146775534999921103646803965350393295991153853789350730701157108693484935142193172054386138916015625 : Int) * (7838182698360712475625 : Int) * (92666677197592974197897388092121650827933940335364243824737189766240451446874788120138182496803500065022012688977589429645968671523010892081 : Int) = (231895484868073957752940119249435448919683365114093661984192083128736083047273596076684084851234209609546247338280737400054931640625 : Int) * 435615166762640071676330098980454228928334602080362486826151382566170966340056297922755729099113225097031062023523849 * 212726012012537674478569 := rfl
  have hBridge15 : (q11EdgeS004G023082F04LogP5 * (q11EdgeS004G023082F04LogY ^ 2)) = N3.frac (231895484868073957752940119249435448919683365114093661984192083128736083047273596076684084851234209609546247338280737400054931640625) (92666677197592974197897388092121650827933940335364243824737189766240451446874788120138182496803500065022012688977589429645968671523010892081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (92666677197592974197897388092121650827933940335364243824737189766240451446874788120138182496803500065022012688977589429645968671523010892081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (92666677197592974197897388092121650827933940335364243824737189766240451446874788120138182496803500065022012688977589429645968671523010892081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231895484868073957752940119249435448919683365114093661984192083128736083047273596076684084851234209609546247338280737400054931640625 : Int) * 92666677197592974197897388092121650827933940335364243824737189766240451446874788120138182496803500065022012688977589429645968671523010892081 = (231895484868073957752940119249435448919683365114093661984192083128736083047273596076684084851234209609546247338280737400054931640625 : Int) * 92666677197592974197897388092121650827933940335364243824737189766240451446874788120138182496803500065022012688977589429645968671523010892081 := rfl
  have hBridge19 : (q11EdgeS004G023082F04LogP5 * (q11EdgeS004G023082F04LogY ^ 2)) = q11EdgeS004G023082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F04LogY ^ 2) 5 q11EdgeS004G023082F04LogP5 q11EdgeS004G023082F04LogP6 q11EdgeS004G023082F04LogP5_exact hBridge19
def q11EdgeS004G023082F04LogPositive : QI := ⟨((4145326629825 : Rat) / 1099511627776), ((4145326632021 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082F04LogPositive_exact : logPos q11EdgeS004G023082F04LogArgument q11EdgeS004G023082F04LogK = q11EdgeS004G023082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082F04LogArgument q11EdgeS004G023082F04LogK q11EdgeS004G023082F04LogDown q11EdgeS004G023082F04LogUp q11EdgeS004G023082F04LogY q11EdgeS004G023082F04LogH0 q11EdgeS004G023082F04LogP6 q11EdgeS004G023082F04LogPositive
    q11EdgeS004G023082F04LogDown_exact q11EdgeS004G023082F04LogUp_exact q11EdgeS004G023082F04LogY_exact q11EdgeS004G023082F04LogH0_exact q11EdgeS004G023082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F04LogDown = N3.frac (186344395219) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G023082F04LogUp = N3.frac (745377580877) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082F04LogY = N3.frac (-88533511725) (461222302163) := rfl
  have hBridge7 : q11EdgeS004G023082F04LogH0 = N3.frac (4851956284207458223333286401744899981453911639808375853860012995497465796604426328704173802573274054344135460478572964) (4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339) := rfl
  have hBridge8 : q11EdgeS004G023082F04LogP6 = N3.frac (231895484868073957752940119249435448919683365114093661984192083128736083047273596076684084851234209609546247338280737400054931640625) (92666677197592974197897388092121650827933940335364243824737189766240451446874788120138182496803500065022012688977589429645968671523010892081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (186344395219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186344395218 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (461222302163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461222302162 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-88533511725 : Int) * 1 < (0 : Int) * 461222302163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88533511724 rfl
  have hBridge16 : q11EdgeS004G023082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G023082F04LogY) = N3.frac (88533511725) (461222302163) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-88533511725) (461222302163))
  have hInt18 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-88533511725 : Int) * (4851956284207458223333286401744899981453911639808375853860012995497465796604426328704173802573274054344135460478572964 : Int) * (2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257 : Int) = (-429560728577068434947925180231665162967002168710088820410922347045527260311464443559229675406558793661914803975268013619562002900 : Int) * 461222302163 * 4791766834389040788439631088784996518211680622883987355087665208227880629740619277150313020090245476067341682258762339 := rfl
  have hBridge22 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogH0) = N3.frac (-429560728577068434947925180231665162967002168710088820410922347045527260311464443559229675406558793661914803975268013619562002900) (2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-429560728577068434947925180231665162967002168710088820410922347045527260311464443559229675406558793661914803975268013619562002900 : Int) * (2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257 : Int) = (-859121457154136869895850360463330325934004337420177640821844694091054520622928887118459350813117587323829607950536027239124005800 : Int) * 1 * 2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogH0)) = N3.frac (-859121457154136869895850360463330325934004337420177640821844694091054520622928887118459350813117587323829607950536027239124005800) (2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (92666677197592974197897388092121650827933940335364243824737189766240451446874788120138182496803500065022012688977589429645968671523010892081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42739938190869408801788491689893010117915726950360580819998942952428424833744014068372975552854341688625572883682041891455527792732017823074923165871203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88533511725 : Int) * (231895484868073957752940119249435448919683365114093661984192083128736083047273596076684084851234209609546247338280737400054931640625 : Int) * (42739938190869408801788491689893010117915726950360580819998942952428424833744014068372975552854341688625572883682041891455527792732017823074923165871203 : Int) = (20530521628542185816887078700792791516561425788616067186025656556330130692896370647538024425297638777187870360653427705949409306049346923828125 : Int) * 461222302163 * 92666677197592974197897388092121650827933940335364243824737189766240451446874788120138182496803500065022012688977589429645968671523010892081 := rfl
  have hBridge32 : ((-q11EdgeS004G023082F04LogY) * q11EdgeS004G023082F04LogP6) = N3.frac (20530521628542185816887078700792791516561425788616067186025656556330130692896370647538024425297638777187870360653427705949409306049346923828125) (42739938190869408801788491689893010117915726950360580819998942952428424833744014068372975552854341688625572883682041891455527792732017823074923165871203) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (461222302163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-88533511725 : Int) * (-88533511725 : Int) * (212726012012537674478569 : Int) = (7838182698360712475625 : Int) * 461222302163 * 461222302163 := rfl
  have hBridge37 : (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) = N3.frac (7838182698360712475625) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G023082F04LogY ^ 2) = (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogY) := pow_two q11EdgeS004G023082F04LogY
  have hBridge39 : (q11EdgeS004G023082F04LogY ^ 2) = N3.frac (7838182698360712475625) (212726012012537674478569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 212726012012537674478569 - (7838182698360712475625 : Int) * 1) * (212726012012537674478569 : Int) = (204887829314176962002944 : Int) * 1 * 212726012012537674478569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G023082F04LogY ^ 2)) = N3.frac (204887829314176962002944) (212726012012537674478569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (42739938190869408801788491689893010117915726950360580819998942952428424833744014068372975552854341688625572883682041891455527792732017823074923165871203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (212726012012537674478569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (41165126343050185019002565701121149877321102444897056158074238052847726017617522570835883880931508096511925323137636597117393366693837590051937822179328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (204887829314176962002944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (20530521628542185816887078700792791516561425788616067186025656556330130692896370647538024425297638777187870360653427705949409306049346923828125 : Int) * 212726012012537674478569 * (41165126343050185019002565701121149877321102444897056158074238052847726017617522570835883880931508096511925323137636597117393366693837590051937822179328 : Int) = (20530521628542185816887078700792791516561425788616067186025656556330130692896370647538024425297638777187870360653427705949409306049346923828125 : Int) * 42739938190869408801788491689893010117915726950360580819998942952428424833744014068372975552854341688625572883682041891455527792732017823074923165871203 * (204887829314176962002944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G023082F04LogY) * q11EdgeS004G023082F04LogP6) / ((1 : Rat) - (q11EdgeS004G023082F04LogY ^ 2))) = N3.frac (20530521628542185816887078700792791516561425788616067186025656556330130692896370647538024425297638777187870360653427705949409306049346923828125) (41165126343050185019002565701121149877321102444897056158074238052847726017617522570835883880931508096511925323137636597117393366693837590051937822179328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (41165126343050185019002565701121149877321102444897056158074238052847726017617522570835883880931508096511925323137636597117393366693837590051937822179328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (20582563171525092509501282850560574938660551222448528079037119026423863008808761285417941940465754048255962661568818298558696683346918795025968911089664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (20530521628542185816887078700792791516561425788616067186025656556330130692896370647538024425297638777187870360653427705949409306049346923828125 : Int) * (20582563171525092509501282850560574938660551222448528079037119026423863008808761285417941940465754048255962661568818298558696683346918795025968911089664 : Int) = (20530521628542185816887078700792791516561425788616067186025656556330130692896370647538024425297638777187870360653427705949409306049346923828125 : Int) * 1 * 41165126343050185019002565701121149877321102444897056158074238052847726017617522570835883880931508096511925323137636597117393366693837590051937822179328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G023082F04LogY) * q11EdgeS004G023082F04LogP6) / ((1 : Rat) - (q11EdgeS004G023082F04LogY ^ 2)))) = N3.frac (20530521628542185816887078700792791516561425788616067186025656556330130692896370647538024425297638777187870360653427705949409306049346923828125) (20582563171525092509501282850560574938660551222448528079037119026423863008808761285417941940465754048255962661568818298558696683346918795025968911089664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G023082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G023082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G023082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G023082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((745377580877 : Int) * 274877906944 - (186344395219 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G023082F04LogUp - q11EdgeS004G023082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (745377580876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (186344395219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (745377580876 : Int) = (1 : Int) * 1099511627776 * (186344395219 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G023082F04LogUp - q11EdgeS004G023082F04LogDown) / q11EdgeS004G023082F04LogDown) = N3.frac (1) (745377580876) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (20582563171525092509501282850560574938660551222448528079037119026423863008808761285417941940465754048255962661568818298558696683346918795025968911089664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-859121457154136869895850360463330325934004337420177640821844694091054520622928887118459350813117587323829607950536027239124005800 : Int) * 20582563171525092509501282850560574938660551222448528079037119026423863008808761285417941940465754048255962661568818298558696683346918795025968911089664 - (20530521628542185816887078700792791516561425788616067186025656556330130692896370647538024425297638777187870360653427705949409306049346923828125 : Int) * 2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257) * (226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304 : Int) = (-88011765462607633434986732760822108804934688500287182338463525351574542745128436995944783132158990073839839550001964275158100308188009340395996498646975 : Int) * 2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257 * 20582563171525092509501282850560574938660551222448528079037119026423863008808761285417941940465754048255962661568818298558696683346918795025968911089664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F04LogY) * q11EdgeS004G023082F04LogP6) / ((1 : Rat) - (q11EdgeS004G023082F04LogY ^ 2))))) = N3.frac (-88011765462607633434986732760822108804934688500287182338463525351574542745128436995944783132158990073839839550001964275158100308188009340395996498646975) (226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G023082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (107959840243709572603470855405886804735787421916453270373062281270343061970184504575537377045213362946899218214634419099877197035224965450899914752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-88011765462607633434986732760822108804934688500287182338463525351574542745128436995944783132158990073839839550001964275158100308188009340395996498646975 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304) * (107959840243709572603470855405886804735787421916453270373062281270343061970184504575537377045213362946899218214634419099877197035224965450899914752000000000000000000000 : Int) = (407025073140146685778012534777823462683122079400411792342343355547220015494821437283957405881220707876861841285630875135583270005109239502229965238918211088360660120629 : Int) * 226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F04LogY) * q11EdgeS004G023082F04LogP6) / ((1 : Rat) - (q11EdgeS004G023082F04LogY ^ 2))))) + ((q11EdgeS004G023082F04LogK : Rat) * L2.lo)) = N3.frac (407025073140146685778012534777823462683122079400411792342343355547220015494821437283957405881220707876861841285630875135583270005109239502229965238918211088360660120629) (107959840243709572603470855405886804735787421916453270373062281270343061970184504575537377045213362946899218214634419099877197035224965450899914752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (20582563171525092509501282850560574938660551222448528079037119026423863008808761285417941940465754048255962661568818298558696683346918795025968911089664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-859121457154136869895850360463330325934004337420177640821844694091054520622928887118459350813117587323829607950536027239124005800 : Int) * 20582563171525092509501282850560574938660551222448528079037119026423863008808761285417941940465754048255962661568818298558696683346918795025968911089664 + (20530521628542185816887078700792791516561425788616067186025656556330130692896370647538024425297638777187870360653427705949409306049346923828125 : Int) * 2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257) * (226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304 : Int) = (-88011765010936157607058644789306377387493275135935814988910047259010098505865561752224628886322452717291786451868816340782690777301004607310364174428225 : Int) * 2210069730785224150021435287315842344663530692643850468382514298023461873571322628560564313322096288491575250310915619872662639257 * 20582563171525092509501282850560574938660551222448528079037119026423863008808761285417941940465754048255962661568818298558696683346918795025968911089664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F04LogY) * q11EdgeS004G023082F04LogP6) / ((1 : Rat) - (q11EdgeS004G023082F04LogY ^ 2))))) = N3.frac (-88011765010936157607058644789306377387493275135935814988910047259010098505865561752224628886322452717291786451868816340782690777301004607310364174428225) (226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (745377580876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-88011765010936157607058644789306377387493275135935814988910047259010098505865561752224628886322452717291786451868816340782690777301004607310364174428225 : Int) * 745377580876 + (1 : Int) * 226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304) * (226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304 : Int) = (-88011765010632407936159378801326490595237214128159116606548525161819148716161140434218493929102216580299047230325318840891222091887607688268768630777921 : Int) * 226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304 * 745377580876 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F04LogY) * q11EdgeS004G023082F04LogP6) / ((1 : Rat) - (q11EdgeS004G023082F04LogY ^ 2))))) + ((q11EdgeS004G023082F04LogUp - q11EdgeS004G023082F04LogDown) / q11EdgeS004G023082F04LogDown)) = N3.frac (-88011765010632407936159378801326490595237214128159116606548525161819148716161140434218493929102216580299047230325318840891222091887607688268768630777921) (226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G023082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (107959840243709572603470855405886804735787421916453270373062281270343061970184504575537377045213362946899218214634419099877197035224965450899914752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-88011765010632407936159378801326490595237214128159116606548525161819148716161140434218493929102216580299047230325318840891222091887607688268768630777921 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304) * (107959840243709572603470855405886804735787421916453270373062281270343061970184504575537377045213362946899218214634419099877197035224965450899914752000000000000000000000 : Int) = (407025073355665267883737729293440964092330643701075293928240132018566392334546810751150181684614144183995695430560467841048477940425298452574099497650983267235493202891 : Int) * 226408194886776017604514111356166324325266063446933808869408309290662493096896374139597361345123294530815589277257001284145663516816106745285658021986304 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F04LogY) * q11EdgeS004G023082F04LogP6) / ((1 : Rat) - (q11EdgeS004G023082F04LogY ^ 2))))) + ((q11EdgeS004G023082F04LogUp - q11EdgeS004G023082F04LogDown) / q11EdgeS004G023082F04LogDown)) + ((q11EdgeS004G023082F04LogK : Rat) * L2.hi)) = N3.frac (407025073355665267883737729293440964092330643701075293928240132018566392334546810751150181684614144183995695430560467841048477940425298452574099497650983267235493202891) (107959840243709572603470855405886804735787421916453270373062281270343061970184504575537377045213362946899218214634419099877197035224965450899914752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (107959840243709572603470855405886804735787421916453270373062281270343061970184504575537377045213362946899218214634419099877197035224965450899914752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4145326629825 : Int) * 107959840243709572603470855405886804735787421916453270373062281270343061970184504575537377045213362946899218214634419099877197035224965450899914752000000000000000000000 ≤ (407025073140146685778012534777823462683122079400411792342343355547220015494821437283957405881220707876861841285630875135583270005109239502229965238918211088360660120629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66128998757158966401855220244826742716109890369847824804373669883003620994256346356669754883081403026814057668014645113987918513303929438898340693401976594680306991104 rfl
  have hInt115 : (407025073140146685778012534777823462683122079400411792342343355547220015494821437283957405881220707876861841285630875135583270005109239502229965238918211088360660120629 : Int) * 1099511627776 < ((4145326629825 : Int)+1) * 107959840243709572603470855405886804735787421916453270373062281270343061970184504575537377045213362946899218214634419099877197035224965450899914752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41830841486550606201615635161060062019677531546605445568688611387339440975928158218867622162131959920085160546619773985889278521921036012001574058598023405319693008895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F04LogY) * q11EdgeS004G023082F04LogP6) / ((1 : Rat) - (q11EdgeS004G023082F04LogY ^ 2))))) + ((q11EdgeS004G023082F04LogK : Rat) * L2.lo))) = N3.frac (4145326629825) 1099511627776 := root129_rdn_cert (4145326629825 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (107959840243709572603470855405886804735787421916453270373062281270343061970184504575537377045213362946899218214634419099877197035224965450899914752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4145326632021 : Int)-1) * 107959840243709572603470855405886804735787421916453270373062281270343061970184504575537377045213362946899218214634419099877197035224965450899914752000000000000000000000 < (407025073355665267883737729293440964092330643701075293928240132018566392334546810751150181684614144183995695430560467841048477940425298452574099497650983267235493202891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59466690856061452584154432556172757765208489296241538653938502846334638161918659829070439250671986591131169044211229177212519720557778906342941445035939032867239100415 rfl
  have hInt119 : (407025073355665267883737729293440964092330643701075293928240132018566392334546810751150181684614144183995695430560467841048477940425298452574099497650983267235493202891 : Int) * 1099511627776 ≤ (4145326632021 : Int) * 107959840243709572603470855405886804735787421916453270373062281270343061970184504575537377045213362946899218214634419099877197035224965450899914752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48493149387648120019316422849714046970578932620211731719123778424008423808265844746466937794541376355768049170423189922664677314667186544556973306964060967132760899584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F04LogY) * q11EdgeS004G023082F04LogP6) / ((1 : Rat) - (q11EdgeS004G023082F04LogY ^ 2))))) + ((q11EdgeS004G023082F04LogUp - q11EdgeS004G023082F04LogDown) / q11EdgeS004G023082F04LogDown)) + ((q11EdgeS004G023082F04LogK : Rat) * L2.hi))) = N3.frac (4145326632021) 1099511627776 := root129_rup_cert (4145326632021 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G023082F04LogPositive.lo = N3.frac (4145326629825) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G023082F04LogPositive.hi = N3.frac (4145326632021) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4145326629825 : Int) * 1099511627776 = (4145326629825 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F04LogY) * q11EdgeS004G023082F04LogP6) / ((1 : Rat) - (q11EdgeS004G023082F04LogY ^ 2))))) + ((q11EdgeS004G023082F04LogK : Rat) * L2.lo))) = q11EdgeS004G023082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4145326632021 : Int) * 1099511627776 = (4145326632021 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G023082F04LogY * q11EdgeS004G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F04LogY) * q11EdgeS004G023082F04LogP6) / ((1 : Rat) - (q11EdgeS004G023082F04LogY ^ 2))))) + ((q11EdgeS004G023082F04LogUp - q11EdgeS004G023082F04LogDown) / q11EdgeS004G023082F04LogDown)) + ((q11EdgeS004G023082F04LogK : Rat) * L2.hi))) = q11EdgeS004G023082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G023082F04LogValue : QI := ⟨((4145326629825 : Rat) / 1099511627776), ((4145326632021 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082F04LogValue_exact : logI q11EdgeS004G023082F04LogArgument = q11EdgeS004G023082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082F04LogArgument q11EdgeS004G023082F04LogK q11EdgeS004G023082F04LogPositive q11EdgeS004G023082F04LogValue q11EdgeS004G023082F04LogK_exact q11EdgeS004G023082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F04LogArgument = N3.frac (5786248916434296576701595709390564133143001) (133364622173725147400178332603100025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt7 : (0 : Int) * 133364622173725147400178332603100025000000 < (5786248916434296576701595709390564133143001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5786248916434296576701595709390564133143000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082F04LogPositive.lo = N3.frac (4145326629825) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G023082F04LogPositive.hi = N3.frac (4145326632021) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G023082F04LogValue.lo = N3.frac (4145326629825) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G023082F04LogValue.hi = N3.frac (4145326632021) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4145326629825 : Int) * 1099511627776 = (4145326629825 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G023082F04LogPositive.lo = q11EdgeS004G023082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4145326632021 : Int) * 1099511627776 = (4145326632021 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G023082F04LogPositive.hi = q11EdgeS004G023082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082F04AtanMagnitude : Rat := ((2387446239029885446501 : Rat) / 293852636837500000000)
def q11EdgeS004G023082F04AtanReduced : Rat := ((293852636837500000000 : Rat) / 2387446239029885446501)
def q11EdgeS004G023082F04AtanRatio : Rat := ((293852636837500000000 : Rat) / 2387446239029885446501)
def q11EdgeS004G023082F04AtanDown : Rat := ((67665270483 : Rat) / 549755813888)
def q11EdgeS004G023082F04AtanUp : Rat := ((135330540967 : Rat) / 1099511627776)
def q11EdgeS004G023082F04AtanIndex : Nat := 0
theorem q11EdgeS004G023082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082F04AtanArgument = q11EdgeS004G023082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082F04AtanArgument = N3.frac (2387446239029885446501) (293852636837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (0 : Int) * 293852636837500000000 ≤ (2387446239029885446501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2387446239029885446501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082F04AtanMagnitude = N3.frac (2387446239029885446501) (293852636837500000000) := rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2387446239029885446501 : Int) * 293852636837500000000 = (2387446239029885446501 : Int) * 293852636837500000000 := rfl
  have hBridge11 : q11EdgeS004G023082F04AtanArgument = q11EdgeS004G023082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082F04AtanMagnitude = q11EdgeS004G023082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G023082F04AtanMagnitude = N3.frac (2387446239029885446501) (293852636837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (1 : Int) * 293852636837500000000 < (2387446239029885446501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2093593602192385446500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2387446239029885446501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2387446239029885446501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293852636837500000000 * (2387446239029885446501 : Int) = (293852636837500000000 : Int) * 1 * (2387446239029885446501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082F04AtanMagnitude) = N3.frac (293852636837500000000) (2387446239029885446501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082F04AtanReduced = N3.frac (293852636837500000000) (2387446239029885446501) := rfl
  have hInt14 : (2387446239029885446501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2387446239029885446501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293852636837500000000 : Int) * 2387446239029885446501 = (293852636837500000000 : Int) * 2387446239029885446501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082F04AtanMagnitude) = q11EdgeS004G023082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082F04AtanIndex_exact : atIdx q11EdgeS004G023082F04AtanReduced = q11EdgeS004G023082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G023082F04AtanReduced = N3.frac (293852636837500000000) (2387446239029885446501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2387446239029885446501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2387446239029885446500 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (293852636837500000000 : Int) * 8 < (1 : Int) * 2387446239029885446501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36625144329885446500 rfl
  have hBridge13 : q11EdgeS004G023082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G023082F04AtanIndex]
theorem q11EdgeS004G023082F04AtanRatio_exact : (q11EdgeS004G023082F04AtanReduced - (q11EdgeS004G023082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082F04AtanReduced * ((q11EdgeS004G023082F04AtanIndex : Rat) / 4)) = q11EdgeS004G023082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G023082F04AtanReduced = N3.frac (293852636837500000000) (2387446239029885446501) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G023082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G023082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G023082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2387446239029885446501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2387446239029885446501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293852636837500000000 : Int) * 1 - (0 : Int) * 2387446239029885446501) * (2387446239029885446501 : Int) = (293852636837500000000 : Int) * 2387446239029885446501 * 1 := rfl
  have hBridge16 : (q11EdgeS004G023082F04AtanReduced - ((q11EdgeS004G023082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (293852636837500000000) (2387446239029885446501) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2387446239029885446501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293852636837500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2387446239029885446501 * 1 := rfl
  have hBridge22 : (q11EdgeS004G023082F04AtanReduced * ((q11EdgeS004G023082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082F04AtanReduced * ((q11EdgeS004G023082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2387446239029885446501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2387446239029885446501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (293852636837500000000 : Int) * 1 * (2387446239029885446501 : Int) = (293852636837500000000 : Int) * 2387446239029885446501 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082F04AtanReduced - ((q11EdgeS004G023082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082F04AtanReduced * ((q11EdgeS004G023082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (293852636837500000000) (2387446239029885446501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082F04AtanRatio = N3.frac (293852636837500000000) (2387446239029885446501) := rfl
  have hInt35 : (2387446239029885446501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2387446239029885446501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (293852636837500000000 : Int) * 2387446239029885446501 = (293852636837500000000 : Int) * 2387446239029885446501 := rfl
  have hBridge38 : ((q11EdgeS004G023082F04AtanReduced - ((q11EdgeS004G023082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082F04AtanReduced * ((q11EdgeS004G023082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082F04AtanDown_exact : rdn q11EdgeS004G023082F04AtanRatio = q11EdgeS004G023082F04AtanDown := by
  have hBridge1 : q11EdgeS004G023082F04AtanRatio = N3.frac (293852636837500000000) (2387446239029885446501) := rfl
  have hInt2 : 0 < (2387446239029885446501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (135330540966 : Int) * 2387446239029885446501 ≤ (293852636837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312865282409218140034 rfl
  have hInt4 : (293852636837500000000 : Int) * 1099511627776 < ((135330540966 : Int)+1) * 2387446239029885446501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2074580956620667306466 rfl
  have hBridge5 : (rdn q11EdgeS004G023082F04AtanRatio) = N3.frac (135330540966) 1099511627776 := root129_rdn_cert (135330540966 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135330540966 : Int) * 549755813888 = (67665270483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082F04AtanRatio) = q11EdgeS004G023082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082F04AtanUp_exact : rup q11EdgeS004G023082F04AtanRatio = q11EdgeS004G023082F04AtanUp := by
  have hBridge1 : q11EdgeS004G023082F04AtanRatio = N3.frac (293852636837500000000) (2387446239029885446501) := rfl
  have hInt2 : 0 < (2387446239029885446501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((135330540967 : Int)-1) * 2387446239029885446501 < (293852636837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312865282409218140033 rfl
  have hInt4 : (293852636837500000000 : Int) * 1099511627776 ≤ (135330540967 : Int) * 2387446239029885446501 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2074580956620667306467 rfl
  have hBridge5 : (rup q11EdgeS004G023082F04AtanRatio) = N3.frac (135330540967) 1099511627776 := root129_rup_cert (135330540967 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082F04AtanUp = N3.frac (135330540967) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135330540967 : Int) * 1099511627776 = (135330540967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082F04AtanRatio) = q11EdgeS004G023082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082F04AtanH0 : Rat := ((966006881619673887165542788566080282273227852872388852249927573742484257722663157360600711229199340223996593511403107013 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G023082F04AtanH1 : Rat := ((3183437893445963649848472863295284180867042109490894159898449486909179254916306744079040986030729 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G023082F04AtanH2 : Rat := ((2103003120969998630785023941469300814176674039419661308125729232722795893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G023082F04AtanH3 : Rat := ((993089997285966508639365610601575189713516735095 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G023082F04AtanH4 : Rat := ((3283338704474392270962383 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G023082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082F04AtanP1 : Rat := ((4578588829537551053289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G023082F04AtanP2 : Rat := ((20963475669966041736501359352054113317717521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G023082F04AtanP3 : Rat := ((95983135530788747931081456150948081757478548607836924718919976569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G023082F04AtanP4 : Rat := ((439467312165258182438702748561086581228567978987662325428726693146367181372169150385441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G023082F04AtanP5 : Rat := ((2012140126426743032555208681015937230082713865157758224794086575904142760961770139243752833938955049880765449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G023082F04AtanP6 : Rat := ((9212762306321761380036619133711189016145229925641196105532232873581632694176705444260845322522379189114274460552000221971509011761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G023082F04AtanH6_exact : hsum (-q11EdgeS004G023082F04AtanDown ^ 2) 6 0 = q11EdgeS004G023082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67665270483 : Int) * (67665270483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04AtanDown ^ 2) = (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) := pow_two q11EdgeS004G023082F04AtanDown
  have hBridge8 : (q11EdgeS004G023082F04AtanDown ^ 2) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F04AtanDown ^ 2)) = N3.frac (-4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082F04AtanH5_exact : hsum (-q11EdgeS004G023082F04AtanDown ^ 2) 5 1 = q11EdgeS004G023082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67665270483 : Int) * (67665270483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04AtanDown ^ 2) = (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) := pow_two q11EdgeS004G023082F04AtanDown
  have hBridge8 : (q11EdgeS004G023082F04AtanDown ^ 2) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F04AtanDown ^ 2)) = N3.frac (-4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4578588829537551053289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH6)) = q11EdgeS004G023082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F04AtanDown ^ 2) 5 0 q11EdgeS004G023082F04AtanH6 q11EdgeS004G023082F04AtanH5 q11EdgeS004G023082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f23da4caace881f7 : q11EdgeS004G023082F04AtanH4 = N3.frac (3283338704474392270962383) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanH4_exact : hsum (-q11EdgeS004G023082F04AtanDown ^ 2) 4 2 = q11EdgeS004G023082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67665270483 : Int) * (67665270483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04AtanDown ^ 2) = (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) := pow_two q11EdgeS004G023082F04AtanDown
  have hBridge8 : (q11EdgeS004G023082F04AtanDown ^ 2) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F04AtanDown ^ 2)) = N3.frac (-4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F04AtanH4 = N3.frac (3283338704474392270962383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f23da4caace881f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4578588829537551053289 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4578588829537551053289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH5) = N3.frac (-4578588829537551053289) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4578588829537551053289 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3283338704474392270962383 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH5)) = N3.frac (3283338704474392270962383) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3283338704474392270962383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3283338704474392270962383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH5)) = q11EdgeS004G023082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F04AtanDown ^ 2) 4 1 q11EdgeS004G023082F04AtanH5 q11EdgeS004G023082F04AtanH4 q11EdgeS004G023082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ce11ee741e1eae04 : q11EdgeS004G023082F04AtanH3 = N3.frac (993089997285966508639365610601575189713516735095) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanH3_exact : hsum (-q11EdgeS004G023082F04AtanDown ^ 2) 3 3 = q11EdgeS004G023082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67665270483 : Int) * (67665270483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04AtanDown ^ 2) = (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) := pow_two q11EdgeS004G023082F04AtanDown
  have hBridge8 : (q11EdgeS004G023082F04AtanDown ^ 2) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F04AtanDown ^ 2)) = N3.frac (-4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F04AtanH3 = N3.frac (993089997285966508639365610601575189713516735095) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ce11ee741e1eae04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F04AtanH4 = N3.frac (3283338704474392270962383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f23da4caace881f7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4578588829537551053289 : Int) * (3283338704474392270962383 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1670339768432749660809673127267055185705269743 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH4) = N3.frac (-1670339768432749660809673127267055185705269743) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1670339768432749660809673127267055185705269743 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (993089997285966508639365610601575189713516735095 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH4)) = N3.frac (993089997285966508639365610601575189713516735095) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (993089997285966508639365610601575189713516735095 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (993089997285966508639365610601575189713516735095 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH4)) = q11EdgeS004G023082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F04AtanDown ^ 2) 3 2 q11EdgeS004G023082F04AtanH4 q11EdgeS004G023082F04AtanH3 q11EdgeS004G023082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_523edad5ed153548 : q11EdgeS004G023082F04AtanH2 = N3.frac (2103003120969998630785023941469300814176674039419661308125729232722795893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanH2_exact : hsum (-q11EdgeS004G023082F04AtanDown ^ 2) 2 4 = q11EdgeS004G023082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67665270483 : Int) * (67665270483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04AtanDown ^ 2) = (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) := pow_two q11EdgeS004G023082F04AtanDown
  have hBridge8 : (q11EdgeS004G023082F04AtanDown ^ 2) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F04AtanDown ^ 2)) = N3.frac (-4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F04AtanH2 = N3.frac (2103003120969998630785023941469300814176674039419661308125729232722795893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_523edad5ed153548
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F04AtanH3 = N3.frac (993089997285966508639365610601575189713516735095) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ce11ee741e1eae04
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4578588829537551053289 : Int) * (993089997285966508639365610601575189713516735095 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-4546950768299003148976172822404605035653504801763550172865645641477455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH3) = N3.frac (-4546950768299003148976172822404605035653504801763550172865645641477455) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-4546950768299003148976172822404605035653504801763550172865645641477455 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2103003120969998630785023941469300814176674039419661308125729232722795893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH3)) = N3.frac (2103003120969998630785023941469300814176674039419661308125729232722795893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2103003120969998630785023941469300814176674039419661308125729232722795893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2103003120969998630785023941469300814176674039419661308125729232722795893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH3)) = q11EdgeS004G023082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F04AtanDown ^ 2) 2 3 q11EdgeS004G023082F04AtanH3 q11EdgeS004G023082F04AtanH2 q11EdgeS004G023082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_81335ead7a2f27f0 : q11EdgeS004G023082F04AtanH1 = N3.frac (3183437893445963649848472863295284180867042109490894159898449486909179254916306744079040986030729) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanH1_exact : hsum (-q11EdgeS004G023082F04AtanDown ^ 2) 1 5 = q11EdgeS004G023082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67665270483 : Int) * (67665270483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04AtanDown ^ 2) = (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) := pow_two q11EdgeS004G023082F04AtanDown
  have hBridge8 : (q11EdgeS004G023082F04AtanDown ^ 2) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F04AtanDown ^ 2)) = N3.frac (-4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F04AtanH1 = N3.frac (3183437893445963649848472863295284180867042109490894159898449486909179254916306744079040986030729) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_81335ead7a2f27f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F04AtanH2 = N3.frac (2103003120969998630785023941469300814176674039419661308125729232722795893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_523edad5ed153548
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4578588829537551053289 : Int) * (2103003120969998630785023941469300814176674039419661308125729232722795893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-9628786598155842917805083166256267994893829528180223301572852034901959852828236034643113342077 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH2) = N3.frac (-9628786598155842917805083166256267994893829528180223301572852034901959852828236034643113342077) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-9628786598155842917805083166256267994893829528180223301572852034901959852828236034643113342077 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3183437893445963649848472863295284180867042109490894159898449486909179254916306744079040986030729 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH2)) = N3.frac (3183437893445963649848472863295284180867042109490894159898449486909179254916306744079040986030729) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3183437893445963649848472863295284180867042109490894159898449486909179254916306744079040986030729 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3183437893445963649848472863295284180867042109490894159898449486909179254916306744079040986030729 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH2)) = q11EdgeS004G023082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F04AtanDown ^ 2) 1 4 q11EdgeS004G023082F04AtanH2 q11EdgeS004G023082F04AtanH1 q11EdgeS004G023082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0870a09a3c4706e9 : q11EdgeS004G023082F04AtanH0 = N3.frac (966006881619673887165542788566080282273227852872388852249927573742484257722663157360600711229199340223996593511403107013) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanH0_exact : hsum (-q11EdgeS004G023082F04AtanDown ^ 2) 0 6 = q11EdgeS004G023082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67665270483 : Int) * (67665270483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F04AtanDown ^ 2) = (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) := pow_two q11EdgeS004G023082F04AtanDown
  have hBridge8 : (q11EdgeS004G023082F04AtanDown ^ 2) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F04AtanDown ^ 2)) = N3.frac (-4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F04AtanH0 = N3.frac (966006881619673887165542788566080282273227852872388852249927573742484257722663157360600711229199340223996593511403107013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0870a09a3c4706e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F04AtanH1 = N3.frac (3183437893445963649848472863295284180867042109490894159898449486909179254916306744079040986030729) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_81335ead7a2f27f0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4578588829537551053289 : Int) * (3183437893445963649848472863295284180867042109490894159898449486909179254916306744079040986030729 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4858551059486080625012759501458361883936922751879753648318375738130326727028112104646809291164981165478720169756839227 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH1) = N3.frac (-4858551059486080625012759501458361883936922751879753648318375738130326727028112104646809291164981165478720169756839227) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4858551059486080625012759501458361883936922751879753648318375738130326727028112104646809291164981165478720169756839227 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966006881619673887165542788566080282273227852872388852249927573742484257722663157360600711229199340223996593511403107013 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH1)) = N3.frac (966006881619673887165542788566080282273227852872388852249927573742484257722663157360600711229199340223996593511403107013) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966006881619673887165542788566080282273227852872388852249927573742484257722663157360600711229199340223996593511403107013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966006881619673887165542788566080282273227852872388852249927573742484257722663157360600711229199340223996593511403107013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082F04AtanDown ^ 2)) * q11EdgeS004G023082F04AtanH1)) = q11EdgeS004G023082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F04AtanDown ^ 2) 0 5 q11EdgeS004G023082F04AtanH1 q11EdgeS004G023082F04AtanH0 q11EdgeS004G023082F04AtanH1_exact hBridge33
theorem q11EdgeS004G023082F04AtanP0_exact : (q11EdgeS004G023082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G023082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b5b7c1b91d4a9eba : q11EdgeS004G023082F04AtanP1 = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanP1_exact : (q11EdgeS004G023082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G023082F04AtanP1 = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b5b7c1b91d4a9eba
  have hBridge2 : q11EdgeS004G023082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67665270483 : Int) * (67665270483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F04AtanDown ^ 2) = (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) := pow_two q11EdgeS004G023082F04AtanDown
  have hBridge10 : (q11EdgeS004G023082F04AtanDown ^ 2) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4578588829537551053289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F04AtanP0 * (q11EdgeS004G023082F04AtanDown ^ 2)) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4578588829537551053289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4578588829537551053289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F04AtanP0 * (q11EdgeS004G023082F04AtanDown ^ 2)) = q11EdgeS004G023082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F04AtanDown ^ 2) 0 q11EdgeS004G023082F04AtanP0 q11EdgeS004G023082F04AtanP1 q11EdgeS004G023082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_005e7c78e47211a0 : q11EdgeS004G023082F04AtanP2 = N3.frac (20963475669966041736501359352054113317717521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanP2_exact : (q11EdgeS004G023082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G023082F04AtanP2 = N3.frac (20963475669966041736501359352054113317717521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_005e7c78e47211a0
  have hBridge2 : q11EdgeS004G023082F04AtanP1 = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b5b7c1b91d4a9eba
  have hBridge3 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67665270483 : Int) * (67665270483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F04AtanDown ^ 2) = (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) := pow_two q11EdgeS004G023082F04AtanDown
  have hBridge10 : (q11EdgeS004G023082F04AtanDown ^ 2) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4578588829537551053289 : Int) * (4578588829537551053289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (20963475669966041736501359352054113317717521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F04AtanP1 * (q11EdgeS004G023082F04AtanDown ^ 2)) = N3.frac (20963475669966041736501359352054113317717521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20963475669966041736501359352054113317717521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (20963475669966041736501359352054113317717521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F04AtanP1 * (q11EdgeS004G023082F04AtanDown ^ 2)) = q11EdgeS004G023082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F04AtanDown ^ 2) 1 q11EdgeS004G023082F04AtanP1 q11EdgeS004G023082F04AtanP2 q11EdgeS004G023082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_575cda8759cf7b7f : q11EdgeS004G023082F04AtanP3 = N3.frac (95983135530788747931081456150948081757478548607836924718919976569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanP3_exact : (q11EdgeS004G023082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G023082F04AtanP3 = N3.frac (95983135530788747931081456150948081757478548607836924718919976569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_575cda8759cf7b7f
  have hBridge2 : q11EdgeS004G023082F04AtanP2 = N3.frac (20963475669966041736501359352054113317717521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_005e7c78e47211a0
  have hBridge3 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67665270483 : Int) * (67665270483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F04AtanDown ^ 2) = (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) := pow_two q11EdgeS004G023082F04AtanDown
  have hBridge10 : (q11EdgeS004G023082F04AtanDown ^ 2) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20963475669966041736501359352054113317717521 : Int) * (4578588829537551053289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (95983135530788747931081456150948081757478548607836924718919976569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F04AtanP2 * (q11EdgeS004G023082F04AtanDown ^ 2)) = N3.frac (95983135530788747931081456150948081757478548607836924718919976569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95983135530788747931081456150948081757478548607836924718919976569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (95983135530788747931081456150948081757478548607836924718919976569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F04AtanP2 * (q11EdgeS004G023082F04AtanDown ^ 2)) = q11EdgeS004G023082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F04AtanDown ^ 2) 2 q11EdgeS004G023082F04AtanP2 q11EdgeS004G023082F04AtanP3 q11EdgeS004G023082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e923ca0ef083cdda : q11EdgeS004G023082F04AtanP4 = N3.frac (439467312165258182438702748561086581228567978987662325428726693146367181372169150385441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanP4_exact : (q11EdgeS004G023082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G023082F04AtanP4 = N3.frac (439467312165258182438702748561086581228567978987662325428726693146367181372169150385441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e923ca0ef083cdda
  have hBridge2 : q11EdgeS004G023082F04AtanP3 = N3.frac (95983135530788747931081456150948081757478548607836924718919976569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_575cda8759cf7b7f
  have hBridge3 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67665270483 : Int) * (67665270483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F04AtanDown ^ 2) = (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) := pow_two q11EdgeS004G023082F04AtanDown
  have hBridge10 : (q11EdgeS004G023082F04AtanDown ^ 2) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95983135530788747931081456150948081757478548607836924718919976569 : Int) * (4578588829537551053289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (439467312165258182438702748561086581228567978987662325428726693146367181372169150385441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F04AtanP3 * (q11EdgeS004G023082F04AtanDown ^ 2)) = N3.frac (439467312165258182438702748561086581228567978987662325428726693146367181372169150385441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (439467312165258182438702748561086581228567978987662325428726693146367181372169150385441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (439467312165258182438702748561086581228567978987662325428726693146367181372169150385441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F04AtanP3 * (q11EdgeS004G023082F04AtanDown ^ 2)) = q11EdgeS004G023082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F04AtanDown ^ 2) 3 q11EdgeS004G023082F04AtanP3 q11EdgeS004G023082F04AtanP4 q11EdgeS004G023082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_31a36f3af2fd1eab : q11EdgeS004G023082F04AtanP5 = N3.frac (2012140126426743032555208681015937230082713865157758224794086575904142760961770139243752833938955049880765449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanP5_exact : (q11EdgeS004G023082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G023082F04AtanP5 = N3.frac (2012140126426743032555208681015937230082713865157758224794086575904142760961770139243752833938955049880765449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_31a36f3af2fd1eab
  have hBridge2 : q11EdgeS004G023082F04AtanP4 = N3.frac (439467312165258182438702748561086581228567978987662325428726693146367181372169150385441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e923ca0ef083cdda
  have hBridge3 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67665270483 : Int) * (67665270483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F04AtanDown ^ 2) = (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) := pow_two q11EdgeS004G023082F04AtanDown
  have hBridge10 : (q11EdgeS004G023082F04AtanDown ^ 2) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (439467312165258182438702748561086581228567978987662325428726693146367181372169150385441 : Int) * (4578588829537551053289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2012140126426743032555208681015937230082713865157758224794086575904142760961770139243752833938955049880765449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F04AtanP4 * (q11EdgeS004G023082F04AtanDown ^ 2)) = N3.frac (2012140126426743032555208681015937230082713865157758224794086575904142760961770139243752833938955049880765449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2012140126426743032555208681015937230082713865157758224794086575904142760961770139243752833938955049880765449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2012140126426743032555208681015937230082713865157758224794086575904142760961770139243752833938955049880765449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F04AtanP4 * (q11EdgeS004G023082F04AtanDown ^ 2)) = q11EdgeS004G023082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F04AtanDown ^ 2) 4 q11EdgeS004G023082F04AtanP4 q11EdgeS004G023082F04AtanP5 q11EdgeS004G023082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d9d5686add4ce04 : q11EdgeS004G023082F04AtanP6 = N3.frac (9212762306321761380036619133711189016145229925641196105532232873581632694176705444260845322522379189114274460552000221971509011761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanP6_exact : (q11EdgeS004G023082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G023082F04AtanP6 = N3.frac (9212762306321761380036619133711189016145229925641196105532232873581632694176705444260845322522379189114274460552000221971509011761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d9d5686add4ce04
  have hBridge2 : q11EdgeS004G023082F04AtanP5 = N3.frac (2012140126426743032555208681015937230082713865157758224794086575904142760961770139243752833938955049880765449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_31a36f3af2fd1eab
  have hBridge3 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67665270483 : Int) * (67665270483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4578588829537551053289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F04AtanDown ^ 2) = (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanDown) := pow_two q11EdgeS004G023082F04AtanDown
  have hBridge10 : (q11EdgeS004G023082F04AtanDown ^ 2) = N3.frac (4578588829537551053289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2012140126426743032555208681015937230082713865157758224794086575904142760961770139243752833938955049880765449 : Int) * (4578588829537551053289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9212762306321761380036619133711189016145229925641196105532232873581632694176705444260845322522379189114274460552000221971509011761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F04AtanP5 * (q11EdgeS004G023082F04AtanDown ^ 2)) = N3.frac (9212762306321761380036619133711189016145229925641196105532232873581632694176705444260845322522379189114274460552000221971509011761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9212762306321761380036619133711189016145229925641196105532232873581632694176705444260845322522379189114274460552000221971509011761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9212762306321761380036619133711189016145229925641196105532232873581632694176705444260845322522379189114274460552000221971509011761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F04AtanP5 * (q11EdgeS004G023082F04AtanDown ^ 2)) = q11EdgeS004G023082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F04AtanDown ^ 2) 5 q11EdgeS004G023082F04AtanP5 q11EdgeS004G023082F04AtanP6 q11EdgeS004G023082F04AtanP5_exact hBridge19
def q11EdgeS004G023082F04AtanSeries : QI := ⟨((256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333 : Rat) / (5005 * 2 ^ 507)), ((256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G023082F04AtanShifted : QI := ⟨((256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333 : Rat) / (5005 * 2 ^ 507)), ((256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G023082F04AtanPositive : QI := ⟨((57930790093105415540795664316285686268017712887078028038386536890180978752266917536770994528283559848734532201004268851653253173504388968944990781697137968607289414420969 : Rat) / (95462799072265625 * 2 ^ 507)), ((57930790093150949201705124606035799884518133338247501411093602451568718551168120980529420530121104464901491636893233847054033730622592678776848526053716380492139381224983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G023082F04AtanValue : QI := ⟨((398113881673 : Rat) / 274877906944), ((796227763347 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fb352f47363e5aa7 : q11EdgeS004G023082F04AtanSeries.lo = N3.frac (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f0e88071746c9ae : q11EdgeS004G023082F04AtanSeries.hi = N3.frac (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanSeries_exact : atser q11EdgeS004G023082F04AtanRatio = q11EdgeS004G023082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082F04AtanRatio q11EdgeS004G023082F04AtanDown q11EdgeS004G023082F04AtanUp q11EdgeS004G023082F04AtanH0 q11EdgeS004G023082F04AtanP6 q11EdgeS004G023082F04AtanSeries
    q11EdgeS004G023082F04AtanDown_exact q11EdgeS004G023082F04AtanUp_exact q11EdgeS004G023082F04AtanH0_exact q11EdgeS004G023082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F04AtanDown = N3.frac (67665270483) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G023082F04AtanUp = N3.frac (135330540967) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082F04AtanH0 = N3.frac (966006881619673887165542788566080282273227852872388852249927573742484257722663157360600711229199340223996593511403107013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0870a09a3c4706e9
  have hBridge7 : q11EdgeS004G023082F04AtanP6 = N3.frac (9212762306321761380036619133711189016145229925641196105532232873581632694176705444260845322522379189114274460552000221971509011761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d9d5686add4ce04
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (67665270483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67665270483 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G023082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (67665270483 : Int) * (966006881619673887165542788566080282273227852872388852249927573742484257722663157360600711229199340223996593511403107013 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (65365116933234594709308474985833902019110952774099520169845272394445125887173484141903839492685948763781871307219693980881239197279 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanH0) = N3.frac (65365116933234594709308474985833902019110952774099520169845272394445125887173484141903839492685948763781871307219693980881239197279) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67665270483 : Int) * (9212762306321761380036619133711189016145229925641196105532232873581632694176705444260845322522379189114274460552000221971509011761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (623384053352848884609161190127420748381005636928737511688484750065845521232222792883728778754702159652107590569550008506378196800480093150563 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanP6) = N3.frac (623384053352848884609161190127420748381005636928737511688484750065845521232222792883728778754702159652107590569550008506378196800480093150563) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (623384053352848884609161190127420748381005636928737511688484750065845521232222792883728778754702159652107590569550008506378196800480093150563 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (623384053352848884609161190127420748381005636928737511688484750065845521232222792883728778754702159652107590569550008506378196800480093150563 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanP6) / (13 : Rat)) = N3.frac (623384053352848884609161190127420748381005636928737511688484750065845521232222792883728778754702159652107590569550008506378196800480093150563) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((65365116933234594709308474985833902019110952774099520169845272394445125887173484141903839492685948763781871307219693980881239197279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (623384053352848884609161190127420748381005636928737511688484750065845521232222792883728778754702159652107590569550008506378196800480093150563 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanH0) - ((q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanP6) / (13 : Rat))) = N3.frac (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((65365116933234594709308474985833902019110952774099520169845272394445125887173484141903839492685948763781871307219693980881239197279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (623384053352848884609161190127420748381005636928737511688484750065845521232222792883728778754702159652107590569550008506378196800480093150563 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (256820127079069305821364919676733344643408276474694937306911364599851464699786855957544087910423430691409924165572698192174794053576755940725550399864975843 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanH0) + ((q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanP6) / (13 : Rat))) = N3.frac (256820127079069305821364919676733344643408276474694937306911364599851464699786855957544087910423430691409924165572698192174794053576755940725550399864975843) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((135330540967 : Int) * 549755813888 - (67665270483 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G023082F04AtanUp - q11EdgeS004G023082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((256820127079069305821364919676733344643408276474694937306911364599851464699786855957544087910423430691409924165572698192174794053576755940725550399864975843 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanH0) + ((q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G023082F04AtanUp - q11EdgeS004G023082F04AtanDown)) = N3.frac (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G023082F04AtanSeries.lo = N3.frac (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb352f47363e5aa7
  have hBridge52 : q11EdgeS004G023082F04AtanSeries.hi = N3.frac (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f0e88071746c9ae
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanH0) - ((q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanP6) / (13 : Rat))) = q11EdgeS004G023082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanH0) + ((q11EdgeS004G023082F04AtanDown * q11EdgeS004G023082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G023082F04AtanUp - q11EdgeS004G023082F04AtanDown)) = q11EdgeS004G023082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_22efbea39c21b5b3 : q11EdgeS004G023082F04AtanShifted.lo = N3.frac (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65e21b1e6bd5f80e : q11EdgeS004G023082F04AtanShifted.hi = N3.frac (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanShifted_exact : atanS q11EdgeS004G023082F04AtanReduced = q11EdgeS004G023082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082F04AtanReduced q11EdgeS004G023082F04AtanRatio q11EdgeS004G023082F04AtanIndex q11EdgeS004G023082F04AtanSeries q11EdgeS004G023082F04AtanShifted
    q11EdgeS004G023082F04AtanIndex_exact q11EdgeS004G023082F04AtanRatio_exact q11EdgeS004G023082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F04AtanSeries.lo = N3.frac (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb352f47363e5aa7
  have hBridge5 : q11EdgeS004G023082F04AtanSeries.hi = N3.frac (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f0e88071746c9ae
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G023082F04AtanSeries.lo) = N3.frac (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G023082F04AtanSeries.hi) = N3.frac (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G023082F04AtanShifted.lo = N3.frac (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22efbea39c21b5b3
  have hBridge17 : q11EdgeS004G023082F04AtanShifted.hi = N3.frac (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65e21b1e6bd5f80e
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G023082F04AtanSeries.lo) = q11EdgeS004G023082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G023082F04AtanSeries.hi) = q11EdgeS004G023082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G023082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3f61183587a38b15 : q11EdgeS004G023082F04AtanPositive.lo = N3.frac (57930790093105415540795664316285686268017712887078028038386536890180978752266917536770994528283559848734532201004268851653253173504388968944990781697137968607289414420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e11d4cdf2b0458b6 : q11EdgeS004G023082F04AtanPositive.hi = N3.frac (57930790093150949201705124606035799884518133338247501411093602451568718551168120980529420530121104464901491636893233847054033730622592678776848526053716380492139381224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G023082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F04AtanPositive_exact : atanP q11EdgeS004G023082F04AtanMagnitude = q11EdgeS004G023082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082F04AtanMagnitude q11EdgeS004G023082F04AtanReduced q11EdgeS004G023082F04AtanShifted q11EdgeS004G023082F04AtanPositive
    q11EdgeS004G023082F04AtanReduced_exact q11EdgeS004G023082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F04AtanMagnitude = N3.frac (2387446239029885446501) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (1 : Int) * 293852636837500000000 < (2387446239029885446501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2093593602192385446500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082F04AtanShifted.lo = N3.frac (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22efbea39c21b5b3
  have hBridge24 : q11EdgeS004G023082F04AtanShifted.hi = N3.frac (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65e21b1e6bd5f80e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (256820127080976575290887812879622125665761157011837482925080087818851718677194691108031505748399765169660995615237607102118963993468322971764959319293440483 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (57930790093105415540795664316285686268017712887078028038386536890180978752266917536770994528283559848734532201004268851653253173504388968944990781697137968607289414420969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082F04AtanShifted.hi) = N3.frac (57930790093105415540795664316285686268017712887078028038386536890180978752266917536770994528283559848734532201004268851653253173504388968944990781697137968607289414420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (256820127078589300100283226035584290527010162498441562966476236715851331442236154906195276359902959531768803502640575347436240547026844729189180728139042333 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (57930790093150949201705124606035799884518133338247501411093602451568718551168120980529420530121104464901491636893233847054033730622592678776848526053716380492139381224983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082F04AtanShifted.lo) = N3.frac (57930790093150949201705124606035799884518133338247501411093602451568718551168120980529420530121104464901491636893233847054033730622592678776848526053716380492139381224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082F04AtanPositive.lo = N3.frac (57930790093105415540795664316285686268017712887078028038386536890180978752266917536770994528283559848734532201004268851653253173504388968944990781697137968607289414420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f61183587a38b15
  have hBridge46 : q11EdgeS004G023082F04AtanPositive.hi = N3.frac (57930790093150949201705124606035799884518133338247501411093602451568718551168120980529420530121104464901491636893233847054033730622592678776848526053716380492139381224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e11d4cdf2b0458b6
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (57930790093105415540795664316285686268017712887078028038386536890180978752266917536770994528283559848734532201004268851653253173504388968944990781697137968607289414420969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (57930790093105415540795664316285686268017712887078028038386536890180978752266917536770994528283559848734532201004268851653253173504388968944990781697137968607289414420969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082F04AtanShifted.hi) = q11EdgeS004G023082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (57930790093150949201705124606035799884518133338247501411093602451568718551168120980529420530121104464901491636893233847054033730622592678776848526053716380492139381224983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (57930790093150949201705124606035799884518133338247501411093602451568718551168120980529420530121104464901491636893233847054033730622592678776848526053716380492139381224983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082F04AtanShifted.lo) = q11EdgeS004G023082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082F04AtanValue_exact : atanI q11EdgeS004G023082F04AtanArgument = q11EdgeS004G023082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082F04AtanArgument q11EdgeS004G023082F04AtanMagnitude q11EdgeS004G023082F04AtanPositive q11EdgeS004G023082F04AtanValue
    q11EdgeS004G023082F04AtanMagnitude_exact q11EdgeS004G023082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F04AtanArgument = N3.frac (2387446239029885446501) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (0 : Int) * 293852636837500000000 ≤ (2387446239029885446501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2387446239029885446501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082F04AtanPositive.lo = N3.frac (57930790093105415540795664316285686268017712887078028038386536890180978752266917536770994528283559848734532201004268851653253173504388968944990781697137968607289414420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f61183587a38b15
  have hBridge10 : q11EdgeS004G023082F04AtanPositive.hi = N3.frac (57930790093150949201705124606035799884518133338247501411093602451568718551168120980529420530121104464901491636893233847054033730622592678776848526053716380492139381224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e11d4cdf2b0458b6
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1592455526692 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (57930790093105415540795664316285686268017712887078028038386536890180978752266917536770994528283559848734532201004268851653253173504388968944990781697137968607289414420969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15830833112749209432744522677406177197307371134458654268504258115528817810960064018730937648447367721325645262303468190533217224331263472455883130517171749133473697234944 rfl
  have hInt13 : (57930790093105415540795664316285686268017712887078028038386536890180978752266917536770994528283559848734532201004268851653253173504388968944990781697137968607289414420969 : Int) * 1099511627776 < ((1592455526692 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24167506712739535829501606308487704044988267147879088093223948176759145204189828918746520388884542206750985240768890587301578598452321469516551636535628250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS004G023082F04AtanPositive.lo) = N3.frac (1592455526692) 1099511627776 := root129_rdn_cert (1592455526692 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1592455526694 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (57930790093150949201705124606035799884518133338247501411093602451568718551168120980529420530121104464901491636893233847054033730622592678776848526053716380492139381224983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25897282912421567911278424450831798808759723717955298924561091602641949447974011677295727643874152936087630448227693270706726039935562290056655788756743023354471207927807 rfl
  have hInt17 : (57930790093150949201705124606035799884518133338247501411093602451568718551168120980529420530121104464901491636893233847054033730622592678776848526053716380492139381224983 : Int) * 1099511627776 ≤ (1592455526694 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14101056913067177350967704535062082433535914564382443437167114689646013567175881260181730393457756991989000054844665507128069782848022651915778978296056976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS004G023082F04AtanPositive.hi) = N3.frac (1592455526694) 1099511627776 := root129_rup_cert (1592455526694 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082F04AtanValue.lo = N3.frac (398113881673) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G023082F04AtanValue.hi = N3.frac (796227763347) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1592455526692 : Int) * 274877906944 = (398113881673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082F04AtanPositive.lo) = q11EdgeS004G023082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1592455526694 : Int) * 549755813888 = (796227763347 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082F04AtanPositive.hi) = q11EdgeS004G023082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082F04 : EV := ⟨⟨((7643378291675 : Rat) / 1099511627776), ((955422287357 : Rat) / 137438953472)⟩, ⟨((4145326629825 : Rat) / 2199023255552), ((4145326632021 : Rat) / 2199023255552)⟩, ⟨((398113881673 : Rat) / 274877906944), ((796227763347 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G023082F04AtU_exact : edge q11EdgeS004G023082F04U q11EdgeS004G023082Y = q11EdgeS004G023082F04 := by
  refine q11Edge082_exact q11EdgeS004G023082F04U q11EdgeS004G023082Y q11EdgeS004G023082F04LogArgument q11EdgeS004G023082F04AtanArgument q11EdgeS004G023082F04LogValue q11EdgeS004G023082F04AtanValue q11EdgeS004G023082F04
    q11EdgeS004G023082F04LogArgument_exact q11EdgeS004G023082F04AtanArgument_exact q11EdgeS004G023082F04LogValue_exact q11EdgeS004G023082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F04U = N3.frac (2387446239029885446501) (365191213166096245000) := rfl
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
  have hInt18 : (0 : Int) * 365191213166096245000 ≤ (2387446239029885446501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2387446239029885446501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082F04LogValue.lo = N3.frac (4145326629825) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G023082F04LogValue.hi = N3.frac (4145326632021) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4145326629825 : Int) * (2199023255552 : Int) = (4145326629825 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.lo) = N3.frac (4145326629825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4145326632021 : Int) * (2199023255552 : Int) = (4145326632021 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.hi) = N3.frac (4145326632021) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082F04AtanValue.lo = N3.frac (398113881673) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G023082F04AtanValue.hi = N3.frac (796227763347) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4145326629825 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1946303374273 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.lo) - (1 : Rat)) = N3.frac (1946303374273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2387446239029885446501 : Int) * (1946303374273 : Int) * (803063970475493369990862602240000 : Int) = (4646694670919249354613551521268773 : Int) * 365191213166096245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.lo) - (1 : Rat))) = N3.frac (4646694670919249354613551521268773) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (398113881673 : Int) * (627393726933979195305361408 : Int) = (731167586820146974557109375 : Int) * 73038242633219249 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082F04AtanValue.lo) = N3.frac (731167586820146974557109375) (627393726933979195305361408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4646694670919249354613551521268773 : Int) * 627393726933979195305361408 + (731167586820146974557109375 : Int) * 803063970475493369990862602240000) * (803063970475493369990862602240000 : Int) = (5582589182049037482046651521268773 : Int) * 803063970475493369990862602240000 * 627393726933979195305361408 := rfl
  have hBridge57 : ((q11EdgeS004G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F04AtanValue.lo)) = N3.frac (5582589182049037482046651521268773) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4145326632021 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1946303376469 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.hi) - (1 : Rat)) = N3.frac (1946303376469) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2387446239029885446501 : Int) * (1946303376469 : Int) * (803063970475493369990862602240000 : Int) = (4646694676162081295523179961784969 : Int) * 365191213166096245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.hi) - (1 : Rat))) = N3.frac (4646694676162081295523179961784969) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (796227763347 : Int) * (1254787453867958390610722816 : Int) = (1462335173642130528094453125 : Int) * 73038242633219249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082F04AtanValue.hi) = N3.frac (1462335173642130528094453125) (1254787453867958390610722816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4646694676162081295523179961784969 : Int) * 1254787453867958390610722816 + (1462335173642130528094453125 : Int) * 803063970475493369990862602240000) * (803063970475493369990862602240000 : Int) = (5582589187293044833503629961784969 : Int) * 803063970475493369990862602240000 * 1254787453867958390610722816 := rfl
  have hBridge77 : ((q11EdgeS004G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F04AtanValue.hi)) = N3.frac (5582589187293044833503629961784969) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (803063970475493369990862602240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7643378291675 : Int) * 803063970475493369990862602240000 ≤ (5582589182049037482046651521268773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 706449165602083051639057676238848 rfl
  have hInt80 : (5582589182049037482046651521268773 : Int) * 1099511627776 < ((7643378291675 : Int)+1) * 803063970475493369990862602240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96614804873410318351804926001151 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F04AtanValue.lo))) = N3.frac (7643378291675) 1099511627776 := root129_rdn_cert (7643378291675 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (803063970475493369990862602240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7643378298856 : Int)-1) * 803063970475493369990862602240000 < (5582589187293044833503629961784969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554200221332576883746227244498943 rfl
  have hInt84 : (5582589187293044833503629961784969 : Int) * 1099511627776 ≤ (7643378298856 : Int) * 803063970475493369990862602240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248863749142916486244635357741056 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F04AtanValue.hi))) = N3.frac (7643378298856) 1099511627776 := root129_rup_cert (7643378298856 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082F04.g.lo = N3.frac (7643378291675) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7643378291675 : Int) * 1099511627776 = (7643378291675 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F04AtanValue.lo))) = q11EdgeS004G023082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082F04.g.hi = N3.frac (955422287357) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7643378298856 : Int) * 137438953472 = (955422287357 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F04AtanValue.hi))) = q11EdgeS004G023082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082F04.l.lo = N3.frac (4145326629825) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4145326629825 : Int) * 2199023255552 = (4145326629825 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.lo) = q11EdgeS004G023082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082F04.l.hi = N3.frac (4145326632021) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4145326632021 : Int) * 2199023255552 = (4145326632021 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F04LogValue.hi) = q11EdgeS004G023082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082F04.a.lo = N3.frac (398113881673) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (398113881673 : Int) * 274877906944 = (398113881673 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G023082F04AtanValue.lo = q11EdgeS004G023082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082F04.a.hi = N3.frac (796227763347) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (796227763347 : Int) * 549755813888 = (796227763347 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G023082F04AtanValue.hi = q11EdgeS004G023082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082F04_exact : edge (q11EdgeS004G023082X + frequencyEdge 4) q11EdgeS004G023082Y = q11EdgeS004G023082F04 := by
  rw [q11EdgeS004G023082F04U_exact]
  exact q11EdgeS004G023082F04AtU_exact

end Li2Lean.P0.Q11Data
end
