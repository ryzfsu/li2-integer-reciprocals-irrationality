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
def q11EdgeS004G023082F02U : Rat := ((1657063812697692956501 : Rat) / 365191213166096245000)
def q11EdgeS004G023082F02LogArgument : Rat := ((2832209851528566506698376195175106278163001 : Rat) / 133364622173725147400178332603100025000000)
def q11EdgeS004G023082F02AtanArgument : Rat := ((1657063812697692956501 : Rat) / 293852636837500000000)
theorem q11EdgeS004G023082F02U_exact : q11EdgeS004G023082X + frequencyEdge 2 = q11EdgeS004G023082F02U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 2 + (5 : Int) * 365191213166096245000) * (365191213166096245000 : Int) = (1657063812697692956501 : Int) * 365191213166096245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G023082X + frequencyEdge 2) = N3.frac (1657063812697692956501) (365191213166096245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082F02U = N3.frac (1657063812697692956501) (365191213166096245000) := rfl
  have hInt9 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1657063812697692956501 : Int) * 365191213166096245000 = (1657063812697692956501 : Int) * 365191213166096245000 := rfl
  have hBridge12 : (q11EdgeS004G023082X + frequencyEdge 2) = q11EdgeS004G023082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082F02LogArgument_exact : q11EdgeS004G023082F02U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082F02LogArgument := by
  have hBridge1 : q11EdgeS004G023082F02U = N3.frac (1657063812697692956501) (365191213166096245000) := rfl
  have hInt2 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1657063812697692956501 : Int) * (1657063812697692956501 : Int) * (133364622173725147400178332603100025000000 : Int) = (2745860479352214844696969945175106278163001 : Int) * 365191213166096245000 * 365191213166096245000 := rfl
  have hBridge6 : (q11EdgeS004G023082F02U * q11EdgeS004G023082F02U) = N3.frac (2745860479352214844696969945175106278163001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02U ^ 2) = (q11EdgeS004G023082F02U * q11EdgeS004G023082F02U) := pow_two q11EdgeS004G023082F02U
  have hBridge8 : (q11EdgeS004G023082F02U ^ 2) = N3.frac (2745860479352214844696969945175106278163001) (133364622173725147400178332603100025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2745860479352214844696969945175106278163001 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 133364622173725147400178332603100025000000) * (133364622173725147400178332603100025000000 : Int) = (2832209851528566506698376195175106278163001 : Int) * 133364622173725147400178332603100025000000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082F02U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (2832209851528566506698376195175106278163001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082F02LogArgument = N3.frac (2832209851528566506698376195175106278163001) (133364622173725147400178332603100025000000) := rfl
  have hInt23 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2832209851528566506698376195175106278163001 : Int) * 133364622173725147400178332603100025000000 = (2832209851528566506698376195175106278163001 : Int) * 133364622173725147400178332603100025000000 := rfl
  have hBridge26 : ((q11EdgeS004G023082F02U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082F02AtanArgument_exact : q11EdgeS004G023082F02U / q11EdgeS004G023082Y = q11EdgeS004G023082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G023082F02U = N3.frac (1657063812697692956501) (365191213166096245000) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1657063812697692956501 : Int) * 73038242633219249 * (293852636837500000000 : Int) = (1657063812697692956501 : Int) * 365191213166096245000 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082F02U / q11EdgeS004G023082Y) = N3.frac (1657063812697692956501) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082F02AtanArgument = N3.frac (1657063812697692956501) (293852636837500000000) := rfl
  have hInt10 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1657063812697692956501 : Int) * 293852636837500000000 = (1657063812697692956501 : Int) * 293852636837500000000 := rfl
  have hBridge13 : (q11EdgeS004G023082F02U / q11EdgeS004G023082Y) = q11EdgeS004G023082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082F02LogK : Int := 4
def q11EdgeS004G023082F02LogDown : Rat := ((1459367378179 : Rat) / 1099511627776)
def q11EdgeS004G023082F02LogUp : Rat := ((364841844545 : Rat) / 274877906944)
def q11EdgeS004G023082F02LogY : Rat := ((359855750403 : Rat) / 2558879005955)
theorem q11EdgeS004G023082F02LogK_exact : logRed q11EdgeS004G023082F02LogArgument = q11EdgeS004G023082F02LogK := by
  have hBridge1 : q11EdgeS004G023082F02LogArgument = N3.frac (2832209851528566506698376195175106278163001) (133364622173725147400178332603100025000000) := rfl
  have hInt2 : (133364622173725147400178332603100025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7011506946679307346955598491712240837001 : Int) * 2832209851528566506698376195175106278163001 + (-148900500933286132410786389101003179158438 : Int) * 133364622173725147400178332603100025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082F02LogArgument.num = (2832209851528566506698376195175106278163001 : Int) ∧ q11EdgeS004G023082F02LogArgument.den = (133364622173725147400178332603100025000000 : Nat) := N3.canonical hInt2 (7011506946679307346955598491712240837001) (-148900500933286132410786389101003179158438) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 2832209851528566506698376195175106278163001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2832209851528566506698376195175106278163001 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2832209851528566506698376195175106278163001 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 133364622173725147400178332603100025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (133364622173725147400178332603100025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 133364622173725147400178332603100025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4267667909559204716805706643299200800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2832209851528566506698376195175106278163001 : Int) * 1 * (4267667909559204716805706643299200800000000 : Int) = (2832209851528566506698376195175106278163001 : Int) * 133364622173725147400178332603100025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082F02LogArgument / pow2z (5 : Int)) = N3.frac (2832209851528566506698376195175106278163001) (4267667909559204716805706643299200800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4267667909559204716805706643299200800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4267667909559204716805706643299200799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2832209851528566506698376195175106278163001 : Int) * 3 ≤ (4 : Int) * 4267667909559204716805706643299200800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8574042083651119347127697987671484365510997 rfl
  have hBridge42 : (q11EdgeS004G023082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (4267667909559204716805706643299200800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4267667909559204716805706643299200799999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (2832209851528566506698376195175106278163001 : Int) * 3 < (2 : Int) * 4267667909559204716805706643299200800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38706264532709913516284701073082765510996 rfl
  have hBridge46 : (q11EdgeS004G023082F02LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G023082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2832209851528566506698376195175106278163001 : Int) - (Nat.log2 133364622173725147400178332603100025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G023082F02LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS004G023082F02LogDown_exact : rdn (q11EdgeS004G023082F02LogArgument / pow2z q11EdgeS004G023082F02LogK) = q11EdgeS004G023082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G023082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G023082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F02LogArgument = N3.frac (2832209851528566506698376195175106278163001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2133833954779602358402853321649600400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2832209851528566506698376195175106278163001 : Int) * 1 * (2133833954779602358402853321649600400000000 : Int) = (2832209851528566506698376195175106278163001 : Int) * 133364622173725147400178332603100025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F02LogArgument / pow2z q11EdgeS004G023082F02LogK) = N3.frac (2832209851528566506698376195175106278163001) (2133833954779602358402853321649600400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2133833954779602358402853321649600400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1459367378179 : Int) * 2133833954779602358402853321649600400000000 ≤ (2832209851528566506698376195175106278163001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1362301973268475924511866185768600967115776 rfl
  have hInt18 : (2832209851528566506698376195175106278163001 : Int) * 1099511627776 < ((1459367378179 : Int)+1) * 2133833954779602358402853321649600400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771531981511126433890987135880999432884223 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082F02LogArgument / pow2z q11EdgeS004G023082F02LogK)) = N3.frac (1459367378179) 1099511627776 := root129_rdn_cert (1459367378179 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082F02LogDown = N3.frac (1459367378179) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1459367378179 : Int) * 1099511627776 = (1459367378179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082F02LogArgument / pow2z q11EdgeS004G023082F02LogK)) = q11EdgeS004G023082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082F02LogUp_exact : rup (q11EdgeS004G023082F02LogArgument / pow2z q11EdgeS004G023082F02LogK) = q11EdgeS004G023082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G023082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G023082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F02LogArgument = N3.frac (2832209851528566506698376195175106278163001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2133833954779602358402853321649600400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2832209851528566506698376195175106278163001 : Int) * 1 * (2133833954779602358402853321649600400000000 : Int) = (2832209851528566506698376195175106278163001 : Int) * 133364622173725147400178332603100025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F02LogArgument / pow2z q11EdgeS004G023082F02LogK) = N3.frac (2832209851528566506698376195175106278163001) (2133833954779602358402853321649600400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2133833954779602358402853321649600400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1459367378180 : Int)-1) * 2133833954779602358402853321649600400000000 < (2832209851528566506698376195175106278163001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1362301973268475924511866185768600967115775 rfl
  have hInt18 : (2832209851528566506698376195175106278163001 : Int) * 1099511627776 ≤ (1459367378180 : Int) * 2133833954779602358402853321649600400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 771531981511126433890987135880999432884224 rfl
  have hBridge19 : (rup (q11EdgeS004G023082F02LogArgument / pow2z q11EdgeS004G023082F02LogK)) = N3.frac (1459367378180) 1099511627776 := root129_rup_cert (1459367378180 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082F02LogUp = N3.frac (364841844545) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1459367378180 : Int) * 274877906944 = (364841844545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082F02LogArgument / pow2z q11EdgeS004G023082F02LogK)) = q11EdgeS004G023082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082F02LogY_exact : logCoordinate q11EdgeS004G023082F02LogDown = q11EdgeS004G023082F02LogY := by
  have hBridge1 : q11EdgeS004G023082F02LogDown = N3.frac (1459367378179) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1459367378179 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (359855750403 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082F02LogDown - (1 : Rat)) = N3.frac (359855750403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1459367378179 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2558879005955 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082F02LogDown + (1 : Rat)) = N3.frac (2558879005955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (359855750403 : Int) * 1099511627776 * (2558879005955 : Int) = (359855750403 : Int) * 1099511627776 * (2558879005955 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082F02LogDown - (1 : Rat)) / (q11EdgeS004G023082F02LogDown + (1 : Rat))) = N3.frac (359855750403) (2558879005955) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082F02LogDown = ((q11EdgeS004G023082F02LogDown - (1 : Rat)) / (q11EdgeS004G023082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082F02LogDown = N3.frac (359855750403) (2558879005955) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt23 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (359855750403 : Int) * 2558879005955 = (359855750403 : Int) * 2558879005955 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082F02LogDown = q11EdgeS004G023082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082F02LogH0 : Rat := ((932988022877506851920717923180286177866789403306515441644615413192528886293925612824171494457429944568055090378835144644156668 : Rat) / 926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125)
def q11EdgeS004G023082F02LogH1 : Rat := ((143246774462787865505460731309353501881296627596326339712374604989244853868958329031955730147226989581 : Rat) / 424629330938671289054339473023936162396863640294966255143954326714753507237897198081855855022715234375)
def q11EdgeS004G023082F02LogH2 : Rat := ((4385365906990711512098108953445717357659317732232545858313925768076464463328 : Rat) / 21616691883097888219276898978943177748541768447579907604460138870608677453125)
def q11EdgeS004G023082F02LogH3 : Rat := ((478991267734507114300653485458074912946005970545767 : Rat) / 3301336016538238278717270994326512911065698216748125)
def q11EdgeS004G023082F02LogH4 : Rat := ((73191944888172694292043956 : Rat) / 648238314944607643620740475)
def q11EdgeS004G023082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082F02LogP1 : Rat := ((129496161098106234662409 : Rat) / 6547861767117248925462025)
def q11EdgeS004G023082F02LogP2 : Rat := ((16769255739146682527519026303333661154197683281 : Rat) / 42874493721275821801522999926318349494359717100625)
def q11EdgeS004G023082F02LogP3 : Rat := ((2171554242691881341858164082020638481881786855818759390714606938483929 : Rat) / 280736258222050496354245441284976334396646343475063735122858946371541265625)
def q11EdgeS004G023082F02LogP4 : Rat := ((281207938044903949753840430301619274192596016788898310640152664908825210465369011227586924961 : Rat) / 1838222211855719866036101614822234469250491949328858247376425656773824706657563628059982056375390625)
def q11EdgeS004G023082F02LogP5 : Rat := ((36415348447129159065624749165109060197870595486568186336488143710597127967383991774943144027241466194818934250491049 : Rat) / 12036424940475771810180661632247985479348834287157540845194147258978127073426294220608730928249052440011451531833167978515625)
def q11EdgeS004G023082F02LogP6 : Rat := ((4715647828953110290224196540499360567227061055297613594443734463883877397466205050999764349471359324520896824502991542215993886032991277041 : Rat) / 78812846680517814916373438130972703485767941906406196817256130660497293744763341504818970936672260860157246965448222162404471468429974562226806640625)
theorem q11EdgeS004G023082F02LogH6_exact : hsum (q11EdgeS004G023082F02LogY ^ 2) 6 0 = q11EdgeS004G023082F02LogH6 := by
  have hBridge1 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt2 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge6 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge8 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082F02LogH5_exact : hsum (q11EdgeS004G023082F02LogY ^ 2) 5 1 = q11EdgeS004G023082F02LogH5 := by
  have hBridge1 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt2 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge6 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge8 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129496161098106234662409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6547861767117248925462025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH6)) = q11EdgeS004G023082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F02LogY ^ 2) 5 0 q11EdgeS004G023082F02LogH6 q11EdgeS004G023082F02LogH5 q11EdgeS004G023082F02LogH6_exact hBridge32
theorem q11EdgeS004G023082F02LogH4_exact : hsum (q11EdgeS004G023082F02LogY ^ 2) 4 2 = q11EdgeS004G023082F02LogH4 := by
  have hBridge1 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt2 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge6 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge8 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F02LogH4 = N3.frac (73191944888172694292043956) (648238314944607643620740475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72026479438289738180082275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129496161098106234662409 : Int) * (1 : Int) * (72026479438289738180082275 : Int) = (129496161098106234662409 : Int) * 6547861767117248925462025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH5) = N3.frac (129496161098106234662409) (72026479438289738180082275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72026479438289738180082275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (648238314944607643620740475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72026479438289738180082275 + (129496161098106234662409 : Int) * 9) * (648238314944607643620740475 : Int) = (73191944888172694292043956 : Int) * 9 * 72026479438289738180082275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH5)) = N3.frac (73191944888172694292043956) (648238314944607643620740475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (648238314944607643620740475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (648238314944607643620740475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73191944888172694292043956 : Int) * 648238314944607643620740475 = (73191944888172694292043956 : Int) * 648238314944607643620740475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH5)) = q11EdgeS004G023082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F02LogY ^ 2) 4 1 q11EdgeS004G023082F02LogH5 q11EdgeS004G023082F02LogH4 q11EdgeS004G023082F02LogH5_exact hBridge32
theorem q11EdgeS004G023082F02LogH3_exact : hsum (q11EdgeS004G023082F02LogY ^ 2) 3 3 = q11EdgeS004G023082F02LogH3 := by
  have hBridge1 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt2 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge6 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge8 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F02LogH3 = N3.frac (478991267734507114300653485458074912946005970545767) (3301336016538238278717270994326512911065698216748125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F02LogH4 = N3.frac (73191944888172694292043956) (648238314944607643620740475) := rfl
  have hInt19 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (648238314944607643620740475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (471619430934034039816752999189501844437956888106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129496161098106234662409 : Int) * (73191944888172694292043956 : Int) * (471619430934034039816752999189501844437956888106875 : Int) = (1053119542924724926271498038367581215435583205556 : Int) * 6547861767117248925462025 * 648238314944607643620740475 := rfl
  have hBridge23 : ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH4) = N3.frac (1053119542924724926271498038367581215435583205556) (471619430934034039816752999189501844437956888106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (471619430934034039816752999189501844437956888106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3301336016538238278717270994326512911065698216748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 471619430934034039816752999189501844437956888106875 + (1053119542924724926271498038367581215435583205556 : Int) * 7) * (3301336016538238278717270994326512911065698216748125 : Int) = (478991267734507114300653485458074912946005970545767 : Int) * 7 * 471619430934034039816752999189501844437956888106875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH4)) = N3.frac (478991267734507114300653485458074912946005970545767) (3301336016538238278717270994326512911065698216748125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3301336016538238278717270994326512911065698216748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3301336016538238278717270994326512911065698216748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (478991267734507114300653485458074912946005970545767 : Int) * 3301336016538238278717270994326512911065698216748125 = (478991267734507114300653485458074912946005970545767 : Int) * 3301336016538238278717270994326512911065698216748125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH4)) = q11EdgeS004G023082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F02LogY ^ 2) 3 2 q11EdgeS004G023082F02LogH4 q11EdgeS004G023082F02LogH3 q11EdgeS004G023082F02LogH4_exact hBridge32
theorem q11EdgeS004G023082F02LogH2_exact : hsum (q11EdgeS004G023082F02LogY ^ 2) 2 4 = q11EdgeS004G023082F02LogH2 := by
  have hBridge1 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt2 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge6 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge8 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F02LogH2 = N3.frac (4385365906990711512098108953445717357659317732232545858313925768076464463328) (21616691883097888219276898978943177748541768447579907604460138870608677453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F02LogH3 = N3.frac (478991267734507114300653485458074912946005970545767) (3301336016538238278717270994326512911065698216748125) := rfl
  have hInt19 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3301336016538238278717270994326512911065698216748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21616691883097888219276898978943177748541768447579907604460138870608677453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129496161098106234662409 : Int) * (478991267734507114300653485458074912946005970545767 : Int) * (21616691883097888219276898978943177748541768447579907604460138870608677453125 : Int) = (62027530371133868242729157657081807950964042716564337421897993954728972703 : Int) * 6547861767117248925462025 * 3301336016538238278717270994326512911065698216748125 := rfl
  have hBridge23 : ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH3) = N3.frac (62027530371133868242729157657081807950964042716564337421897993954728972703) (21616691883097888219276898978943177748541768447579907604460138870608677453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21616691883097888219276898978943177748541768447579907604460138870608677453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21616691883097888219276898978943177748541768447579907604460138870608677453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21616691883097888219276898978943177748541768447579907604460138870608677453125 + (62027530371133868242729157657081807950964042716564337421897993954728972703 : Int) * 5) * (21616691883097888219276898978943177748541768447579907604460138870608677453125 : Int) = (4385365906990711512098108953445717357659317732232545858313925768076464463328 : Int) * 5 * 21616691883097888219276898978943177748541768447579907604460138870608677453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH3)) = N3.frac (4385365906990711512098108953445717357659317732232545858313925768076464463328) (21616691883097888219276898978943177748541768447579907604460138870608677453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21616691883097888219276898978943177748541768447579907604460138870608677453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21616691883097888219276898978943177748541768447579907604460138870608677453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4385365906990711512098108953445717357659317732232545858313925768076464463328 : Int) * 21616691883097888219276898978943177748541768447579907604460138870608677453125 = (4385365906990711512098108953445717357659317732232545858313925768076464463328 : Int) * 21616691883097888219276898978943177748541768447579907604460138870608677453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH3)) = q11EdgeS004G023082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F02LogY ^ 2) 2 3 q11EdgeS004G023082F02LogH3 q11EdgeS004G023082F02LogH2 q11EdgeS004G023082F02LogH3_exact hBridge32
theorem q11EdgeS004G023082F02LogH1_exact : hsum (q11EdgeS004G023082F02LogY ^ 2) 1 5 = q11EdgeS004G023082F02LogH1 := by
  have hBridge1 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt2 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge6 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge8 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F02LogH1 = N3.frac (143246774462787865505460731309353501881296627596326339712374604989244853868958329031955730147226989581) (424629330938671289054339473023936162396863640294966255143954326714753507237897198081855855022715234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F02LogH2 = N3.frac (4385365906990711512098108953445717357659317732232545858313925768076464463328) (21616691883097888219276898978943177748541768447579907604460138870608677453125) := rfl
  have hInt19 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21616691883097888219276898978943177748541768447579907604460138870608677453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141543110312890429684779824341312054132287880098322085047984775571584502412632399360618618340905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129496161098106234662409 : Int) * (4385365906990711512098108953445717357659317732232545858313925768076464463328 : Int) * (141543110312890429684779824341312054132287880098322085047984775571584502412632399360618618340905078125 : Int) = (567888049965811940226968989347149249669582499334751554796609805886783818775309890445703935440637152 : Int) * 6547861767117248925462025 * 21616691883097888219276898978943177748541768447579907604460138870608677453125 := rfl
  have hBridge23 : ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH2) = N3.frac (567888049965811940226968989347149249669582499334751554796609805886783818775309890445703935440637152) (141543110312890429684779824341312054132287880098322085047984775571584502412632399360618618340905078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141543110312890429684779824341312054132287880098322085047984775571584502412632399360618618340905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (424629330938671289054339473023936162396863640294966255143954326714753507237897198081855855022715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141543110312890429684779824341312054132287880098322085047984775571584502412632399360618618340905078125 + (567888049965811940226968989347149249669582499334751554796609805886783818775309890445703935440637152 : Int) * 3) * (424629330938671289054339473023936162396863640294966255143954326714753507237897198081855855022715234375 : Int) = (143246774462787865505460731309353501881296627596326339712374604989244853868958329031955730147226989581 : Int) * 3 * 141543110312890429684779824341312054132287880098322085047984775571584502412632399360618618340905078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH2)) = N3.frac (143246774462787865505460731309353501881296627596326339712374604989244853868958329031955730147226989581) (424629330938671289054339473023936162396863640294966255143954326714753507237897198081855855022715234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (424629330938671289054339473023936162396863640294966255143954326714753507237897198081855855022715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (424629330938671289054339473023936162396863640294966255143954326714753507237897198081855855022715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143246774462787865505460731309353501881296627596326339712374604989244853868958329031955730147226989581 : Int) * 424629330938671289054339473023936162396863640294966255143954326714753507237897198081855855022715234375 = (143246774462787865505460731309353501881296627596326339712374604989244853868958329031955730147226989581 : Int) * 424629330938671289054339473023936162396863640294966255143954326714753507237897198081855855022715234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH2)) = q11EdgeS004G023082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F02LogY ^ 2) 1 4 q11EdgeS004G023082F02LogH2 q11EdgeS004G023082F02LogH1 q11EdgeS004G023082F02LogH2_exact hBridge32
theorem q11EdgeS004G023082F02LogH0_exact : hsum (q11EdgeS004G023082F02LogY ^ 2) 0 6 = q11EdgeS004G023082F02LogH0 := by
  have hBridge1 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt2 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge6 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge8 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F02LogH0 = N3.frac (932988022877506851920717923180286177866789403306515441644615413192528886293925612824171494457429944568055090378835144644156668) (926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F02LogH1 = N3.frac (143246774462787865505460731309353501881296627596326339712374604989244853868958329031955730147226989581) (424629330938671289054339473023936162396863640294966255143954326714753507237897198081855855022715234375) := rfl
  have hInt19 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (424629330938671289054339473023936162396863640294966255143954326714753507237897198081855855022715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129496161098106234662409 : Int) * (143246774462787865505460731309353501881296627596326339712374604989244853868958329031955730147226989581 : Int) * (926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125 : Int) = (6183302460872422536806977497191295956929163195384796564666074251213101640100957837299212982252906687173322427681210298453543 : Int) * 6547861767117248925462025 * 424629330938671289054339473023936162396863640294966255143954326714753507237897198081855855022715234375 := rfl
  have hBridge23 : ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH1) = N3.frac (6183302460872422536806977497191295956929163195384796564666074251213101640100957837299212982252906687173322427681210298453543) (926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125 + (6183302460872422536806977497191295956929163195384796564666074251213101640100957837299212982252906687173322427681210298453543 : Int) * 1) * (926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125 : Int) = (932988022877506851920717923180286177866789403306515441644615413192528886293925612824171494457429944568055090378835144644156668 : Int) * 1 * 926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH1)) = N3.frac (932988022877506851920717923180286177866789403306515441644615413192528886293925612824171494457429944568055090378835144644156668) (926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (932988022877506851920717923180286177866789403306515441644615413192528886293925612824171494457429944568055090378835144644156668 : Int) * 926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125 = (932988022877506851920717923180286177866789403306515441644615413192528886293925612824171494457429944568055090378835144644156668 : Int) * 926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082F02LogY ^ 2) * q11EdgeS004G023082F02LogH1)) = q11EdgeS004G023082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F02LogY ^ 2) 0 5 q11EdgeS004G023082F02LogH1 q11EdgeS004G023082F02LogH0 q11EdgeS004G023082F02LogH1_exact hBridge32
theorem q11EdgeS004G023082F02LogP0_exact : (q11EdgeS004G023082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082F02LogP0 := by
  have hBridge1 : q11EdgeS004G023082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082F02LogP1_exact : (q11EdgeS004G023082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082F02LogP1 := by
  have hBridge1 : q11EdgeS004G023082F02LogP1 = N3.frac (129496161098106234662409) (6547861767117248925462025) := rfl
  have hBridge2 : q11EdgeS004G023082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt4 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge8 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge10 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (129496161098106234662409 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 1 * 6547861767117248925462025 := rfl
  have hBridge15 : (q11EdgeS004G023082F02LogP0 * (q11EdgeS004G023082F02LogY ^ 2)) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129496161098106234662409 : Int) * 6547861767117248925462025 = (129496161098106234662409 : Int) * 6547861767117248925462025 := rfl
  have hBridge19 : (q11EdgeS004G023082F02LogP0 * (q11EdgeS004G023082F02LogY ^ 2)) = q11EdgeS004G023082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F02LogY ^ 2) 0 q11EdgeS004G023082F02LogP0 q11EdgeS004G023082F02LogP1 q11EdgeS004G023082F02LogP0_exact hBridge19
theorem q11EdgeS004G023082F02LogP2_exact : (q11EdgeS004G023082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082F02LogP2 := by
  have hBridge1 : q11EdgeS004G023082F02LogP2 = N3.frac (16769255739146682527519026303333661154197683281) (42874493721275821801522999926318349494359717100625) := rfl
  have hBridge2 : q11EdgeS004G023082F02LogP1 = N3.frac (129496161098106234662409) (6547861767117248925462025) := rfl
  have hBridge3 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt4 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge8 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge10 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge9.trans hBridge8
  have hInt11 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42874493721275821801522999926318349494359717100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129496161098106234662409 : Int) * (129496161098106234662409 : Int) * (42874493721275821801522999926318349494359717100625 : Int) = (16769255739146682527519026303333661154197683281 : Int) * 6547861767117248925462025 * 6547861767117248925462025 := rfl
  have hBridge15 : (q11EdgeS004G023082F02LogP1 * (q11EdgeS004G023082F02LogY ^ 2)) = N3.frac (16769255739146682527519026303333661154197683281) (42874493721275821801522999926318349494359717100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42874493721275821801522999926318349494359717100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42874493721275821801522999926318349494359717100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16769255739146682527519026303333661154197683281 : Int) * 42874493721275821801522999926318349494359717100625 = (16769255739146682527519026303333661154197683281 : Int) * 42874493721275821801522999926318349494359717100625 := rfl
  have hBridge19 : (q11EdgeS004G023082F02LogP1 * (q11EdgeS004G023082F02LogY ^ 2)) = q11EdgeS004G023082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F02LogY ^ 2) 1 q11EdgeS004G023082F02LogP1 q11EdgeS004G023082F02LogP2 q11EdgeS004G023082F02LogP1_exact hBridge19
theorem q11EdgeS004G023082F02LogP3_exact : (q11EdgeS004G023082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082F02LogP3 := by
  have hBridge1 : q11EdgeS004G023082F02LogP3 = N3.frac (2171554242691881341858164082020638481881786855818759390714606938483929) (280736258222050496354245441284976334396646343475063735122858946371541265625) := rfl
  have hBridge2 : q11EdgeS004G023082F02LogP2 = N3.frac (16769255739146682527519026303333661154197683281) (42874493721275821801522999926318349494359717100625) := rfl
  have hBridge3 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt4 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge8 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge10 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge9.trans hBridge8
  have hInt11 : (42874493721275821801522999926318349494359717100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (280736258222050496354245441284976334396646343475063735122858946371541265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16769255739146682527519026303333661154197683281 : Int) * (129496161098106234662409 : Int) * (280736258222050496354245441284976334396646343475063735122858946371541265625 : Int) = (2171554242691881341858164082020638481881786855818759390714606938483929 : Int) * 42874493721275821801522999926318349494359717100625 * 6547861767117248925462025 := rfl
  have hBridge15 : (q11EdgeS004G023082F02LogP2 * (q11EdgeS004G023082F02LogY ^ 2)) = N3.frac (2171554242691881341858164082020638481881786855818759390714606938483929) (280736258222050496354245441284976334396646343475063735122858946371541265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (280736258222050496354245441284976334396646343475063735122858946371541265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (280736258222050496354245441284976334396646343475063735122858946371541265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2171554242691881341858164082020638481881786855818759390714606938483929 : Int) * 280736258222050496354245441284976334396646343475063735122858946371541265625 = (2171554242691881341858164082020638481881786855818759390714606938483929 : Int) * 280736258222050496354245441284976334396646343475063735122858946371541265625 := rfl
  have hBridge19 : (q11EdgeS004G023082F02LogP2 * (q11EdgeS004G023082F02LogY ^ 2)) = q11EdgeS004G023082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F02LogY ^ 2) 2 q11EdgeS004G023082F02LogP2 q11EdgeS004G023082F02LogP3 q11EdgeS004G023082F02LogP2_exact hBridge19
theorem q11EdgeS004G023082F02LogP4_exact : (q11EdgeS004G023082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082F02LogP4 := by
  have hBridge1 : q11EdgeS004G023082F02LogP4 = N3.frac (281207938044903949753840430301619274192596016788898310640152664908825210465369011227586924961) (1838222211855719866036101614822234469250491949328858247376425656773824706657563628059982056375390625) := rfl
  have hBridge2 : q11EdgeS004G023082F02LogP3 = N3.frac (2171554242691881341858164082020638481881786855818759390714606938483929) (280736258222050496354245441284976334396646343475063735122858946371541265625) := rfl
  have hBridge3 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt4 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge8 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge10 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge9.trans hBridge8
  have hInt11 : (280736258222050496354245441284976334396646343475063735122858946371541265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1838222211855719866036101614822234469250491949328858247376425656773824706657563628059982056375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2171554242691881341858164082020638481881786855818759390714606938483929 : Int) * (129496161098106234662409 : Int) * (1838222211855719866036101614822234469250491949328858247376425656773824706657563628059982056375390625 : Int) = (281207938044903949753840430301619274192596016788898310640152664908825210465369011227586924961 : Int) * 280736258222050496354245441284976334396646343475063735122858946371541265625 * 6547861767117248925462025 := rfl
  have hBridge15 : (q11EdgeS004G023082F02LogP3 * (q11EdgeS004G023082F02LogY ^ 2)) = N3.frac (281207938044903949753840430301619274192596016788898310640152664908825210465369011227586924961) (1838222211855719866036101614822234469250491949328858247376425656773824706657563628059982056375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1838222211855719866036101614822234469250491949328858247376425656773824706657563628059982056375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1838222211855719866036101614822234469250491949328858247376425656773824706657563628059982056375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (281207938044903949753840430301619274192596016788898310640152664908825210465369011227586924961 : Int) * 1838222211855719866036101614822234469250491949328858247376425656773824706657563628059982056375390625 = (281207938044903949753840430301619274192596016788898310640152664908825210465369011227586924961 : Int) * 1838222211855719866036101614822234469250491949328858247376425656773824706657563628059982056375390625 := rfl
  have hBridge19 : (q11EdgeS004G023082F02LogP3 * (q11EdgeS004G023082F02LogY ^ 2)) = q11EdgeS004G023082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F02LogY ^ 2) 3 q11EdgeS004G023082F02LogP3 q11EdgeS004G023082F02LogP4 q11EdgeS004G023082F02LogP3_exact hBridge19
theorem q11EdgeS004G023082F02LogP5_exact : (q11EdgeS004G023082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082F02LogP5 := by
  have hBridge1 : q11EdgeS004G023082F02LogP5 = N3.frac (36415348447129159065624749165109060197870595486568186336488143710597127967383991774943144027241466194818934250491049) (12036424940475771810180661632247985479348834287157540845194147258978127073426294220608730928249052440011451531833167978515625) := rfl
  have hBridge2 : q11EdgeS004G023082F02LogP4 = N3.frac (281207938044903949753840430301619274192596016788898310640152664908825210465369011227586924961) (1838222211855719866036101614822234469250491949328858247376425656773824706657563628059982056375390625) := rfl
  have hBridge3 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt4 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge8 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge10 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge9.trans hBridge8
  have hInt11 : (1838222211855719866036101614822234469250491949328858247376425656773824706657563628059982056375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12036424940475771810180661632247985479348834287157540845194147258978127073426294220608730928249052440011451531833167978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (281207938044903949753840430301619274192596016788898310640152664908825210465369011227586924961 : Int) * (129496161098106234662409 : Int) * (12036424940475771810180661632247985479348834287157540845194147258978127073426294220608730928249052440011451531833167978515625 : Int) = (36415348447129159065624749165109060197870595486568186336488143710597127967383991774943144027241466194818934250491049 : Int) * 1838222211855719866036101614822234469250491949328858247376425656773824706657563628059982056375390625 * 6547861767117248925462025 := rfl
  have hBridge15 : (q11EdgeS004G023082F02LogP4 * (q11EdgeS004G023082F02LogY ^ 2)) = N3.frac (36415348447129159065624749165109060197870595486568186336488143710597127967383991774943144027241466194818934250491049) (12036424940475771810180661632247985479348834287157540845194147258978127073426294220608730928249052440011451531833167978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12036424940475771810180661632247985479348834287157540845194147258978127073426294220608730928249052440011451531833167978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12036424940475771810180661632247985479348834287157540845194147258978127073426294220608730928249052440011451531833167978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36415348447129159065624749165109060197870595486568186336488143710597127967383991774943144027241466194818934250491049 : Int) * 12036424940475771810180661632247985479348834287157540845194147258978127073426294220608730928249052440011451531833167978515625 = (36415348447129159065624749165109060197870595486568186336488143710597127967383991774943144027241466194818934250491049 : Int) * 12036424940475771810180661632247985479348834287157540845194147258978127073426294220608730928249052440011451531833167978515625 := rfl
  have hBridge19 : (q11EdgeS004G023082F02LogP4 * (q11EdgeS004G023082F02LogY ^ 2)) = q11EdgeS004G023082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F02LogY ^ 2) 4 q11EdgeS004G023082F02LogP4 q11EdgeS004G023082F02LogP5 q11EdgeS004G023082F02LogP4_exact hBridge19
theorem q11EdgeS004G023082F02LogP6_exact : (q11EdgeS004G023082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082F02LogP6 := by
  have hBridge1 : q11EdgeS004G023082F02LogP6 = N3.frac (4715647828953110290224196540499360567227061055297613594443734463883877397466205050999764349471359324520896824502991542215993886032991277041) (78812846680517814916373438130972703485767941906406196817256130660497293744763341504818970936672260860157246965448222162404471468429974562226806640625) := rfl
  have hBridge2 : q11EdgeS004G023082F02LogP5 = N3.frac (36415348447129159065624749165109060197870595486568186336488143710597127967383991774943144027241466194818934250491049) (12036424940475771810180661632247985479348834287157540845194147258978127073426294220608730928249052440011451531833167978515625) := rfl
  have hBridge3 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hInt4 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge8 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge10 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge9.trans hBridge8
  have hInt11 : (12036424940475771810180661632247985479348834287157540845194147258978127073426294220608730928249052440011451531833167978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78812846680517814916373438130972703485767941906406196817256130660497293744763341504818970936672260860157246965448222162404471468429974562226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36415348447129159065624749165109060197870595486568186336488143710597127967383991774943144027241466194818934250491049 : Int) * (129496161098106234662409 : Int) * (78812846680517814916373438130972703485767941906406196817256130660497293744763341504818970936672260860157246965448222162404471468429974562226806640625 : Int) = (4715647828953110290224196540499360567227061055297613594443734463883877397466205050999764349471359324520896824502991542215993886032991277041 : Int) * 12036424940475771810180661632247985479348834287157540845194147258978127073426294220608730928249052440011451531833167978515625 * 6547861767117248925462025 := rfl
  have hBridge15 : (q11EdgeS004G023082F02LogP5 * (q11EdgeS004G023082F02LogY ^ 2)) = N3.frac (4715647828953110290224196540499360567227061055297613594443734463883877397466205050999764349471359324520896824502991542215993886032991277041) (78812846680517814916373438130972703485767941906406196817256130660497293744763341504818970936672260860157246965448222162404471468429974562226806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78812846680517814916373438130972703485767941906406196817256130660497293744763341504818970936672260860157246965448222162404471468429974562226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78812846680517814916373438130972703485767941906406196817256130660497293744763341504818970936672260860157246965448222162404471468429974562226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4715647828953110290224196540499360567227061055297613594443734463883877397466205050999764349471359324520896824502991542215993886032991277041 : Int) * 78812846680517814916373438130972703485767941906406196817256130660497293744763341504818970936672260860157246965448222162404471468429974562226806640625 = (4715647828953110290224196540499360567227061055297613594443734463883877397466205050999764349471359324520896824502991542215993886032991277041 : Int) * 78812846680517814916373438130972703485767941906406196817256130660497293744763341504818970936672260860157246965448222162404471468429974562226806640625 := rfl
  have hBridge19 : (q11EdgeS004G023082F02LogP5 * (q11EdgeS004G023082F02LogY ^ 2)) = q11EdgeS004G023082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F02LogY ^ 2) 5 q11EdgeS004G023082F02LogP5 q11EdgeS004G023082F02LogP6 q11EdgeS004G023082F02LogP5_exact hBridge19
def q11EdgeS004G023082F02LogPositive : QI := ⟨((3359805888913 : Rat) / 1099511627776), ((3359805888953 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082F02LogPositive_exact : logPos q11EdgeS004G023082F02LogArgument q11EdgeS004G023082F02LogK = q11EdgeS004G023082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082F02LogArgument q11EdgeS004G023082F02LogK q11EdgeS004G023082F02LogDown q11EdgeS004G023082F02LogUp q11EdgeS004G023082F02LogY q11EdgeS004G023082F02LogH0 q11EdgeS004G023082F02LogP6 q11EdgeS004G023082F02LogPositive
    q11EdgeS004G023082F02LogDown_exact q11EdgeS004G023082F02LogUp_exact q11EdgeS004G023082F02LogY_exact q11EdgeS004G023082F02LogH0_exact q11EdgeS004G023082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F02LogDown = N3.frac (1459367378179) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082F02LogUp = N3.frac (364841844545) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G023082F02LogY = N3.frac (359855750403) (2558879005955) := rfl
  have hBridge7 : q11EdgeS004G023082F02LogH0 = N3.frac (932988022877506851920717923180286177866789403306515441644615413192528886293925612824171494457429944568055090378835144644156668) (926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125) := rfl
  have hBridge8 : q11EdgeS004G023082F02LogP6 = N3.frac (4715647828953110290224196540499360567227061055297613594443734463883877397466205050999764349471359324520896824502991542215993886032991277041) (78812846680517814916373438130972703485767941906406196817256130660497293744763341504818970936672260860157246965448222162404471468429974562226806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1459367378179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1459367378178 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2558879005955 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2558879005954 rfl
  have hInt15 : (0 : Int) * 2558879005955 ≤ (359855750403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359855750403 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G023082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359855750403 : Int) * (932988022877506851920717923180286177866789403306515441644615413192528886293925612824171494457429944568055090378835144644156668 : Int) * (2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375 : Int) = (335741105089596559547704150108533590792542230499234723672130035958737388290554463023503873234740408041340158250519706524952044172236137204 : Int) * 2558879005955 * 926804720416634429383910945683094881909860240111130645079949338941315784653824654986872281475177037880881767951153934345703125 := rfl
  have hBridge21 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogH0) = N3.frac (335741105089596559547704150108533590792542230499234723672130035958737388290554463023503873234740408041340158250519706524952044172236137204) (2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (335741105089596559547704150108533590792542230499234723672130035958737388290554463023503873234740408041340158250519706524952044172236137204 : Int) * (2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375 : Int) = (671482210179193119095408300217067181585084460998469447344260071917474776581108926047007746469480816082680316501039413049904088344472274408 : Int) * 1 * 2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogH0)) = N3.frac (671482210179193119095408300217067181585084460998469447344260071917474776581108926047007746469480816082680316501039413049904088344472274408) (2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (78812846680517814916373438130972703485767941906406196817256130660497293744763341504818970936672260860157246965448222162404471468429974562226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (201672538770327247697878334818149124592900834675270876558192452415162912603567658796575362192657950125461629379935586957955554523783252472316867267816492919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359855750403 : Int) * (4715647828953110290224196540499360567227061055297613594443734463883877397466205050999764349471359324520896824502991542215993886032991277041 : Int) * (201672538770327247697878334818149124592900834675270876558192452415162912603567658796575362192657950125461629379935586957955554523783252472316867267816492919921875 : Int) = (1696952988124199293389449361189153977261161784942419818523684176862605602718451909460189085355183146081918525236063818942498733366862136814342320397523 : Int) * 2558879005955 * 78812846680517814916373438130972703485767941906406196817256130660497293744763341504818970936672260860157246965448222162404471468429974562226806640625 := rfl
  have hBridge31 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogP6) = N3.frac (1696952988124199293389449361189153977261161784942419818523684176862605602718451909460189085355183146081918525236063818942498733366862136814342320397523) (201672538770327247697878334818149124592900834675270876558192452415162912603567658796575362192657950125461629379935586957955554523783252472316867267816492919921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2558879005955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (359855750403 : Int) * (359855750403 : Int) * (6547861767117248925462025 : Int) = (129496161098106234662409 : Int) * 2558879005955 * 2558879005955 := rfl
  have hBridge36 : (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) = N3.frac (129496161098106234662409) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G023082F02LogY ^ 2) = (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogY) := pow_two q11EdgeS004G023082F02LogY
  have hBridge38 : (q11EdgeS004G023082F02LogY ^ 2) = N3.frac (129496161098106234662409) (6547861767117248925462025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6547861767117248925462025 - (129496161098106234662409 : Int) * 1) * (6547861767117248925462025 : Int) = (6418365606019142690799616 : Int) * 1 * 6547861767117248925462025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G023082F02LogY ^ 2)) = N3.frac (6418365606019142690799616) (6547861767117248925462025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (201672538770327247697878334818149124592900834675270876558192452415162912603567658796575362192657950125461629379935586957955554523783252472316867267816492919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6547861767117248925462025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (197684088723807087062067621360330787004647615296632978745779768941026124024511467041784987835386045134156950714167941535345058249346423077973091627827200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6418365606019142690799616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1696952988124199293389449361189153977261161784942419818523684176862605602718451909460189085355183146081918525236063818942498733366862136814342320397523 : Int) * 6547861767117248925462025 * (197684088723807087062067621360330787004647615296632978745779768941026124024511467041784987835386045134156950714167941535345058249346423077973091627827200000000000 : Int) = (1696952988124199293389449361189153977261161784942419818523684176862605602718451909460189085355183146081918525236063818942498733366862136814342320397523 : Int) * 201672538770327247697878334818149124592900834675270876558192452415162912603567658796575362192657950125461629379935586957955554523783252472316867267816492919921875 * (6418365606019142690799616 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogP6) / ((1 : Rat) - (q11EdgeS004G023082F02LogY ^ 2))) = N3.frac (1696952988124199293389449361189153977261161784942419818523684176862605602718451909460189085355183146081918525236063818942498733366862136814342320397523) (197684088723807087062067621360330787004647615296632978745779768941026124024511467041784987835386045134156950714167941535345058249346423077973091627827200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (197684088723807087062067621360330787004647615296632978745779768941026124024511467041784987835386045134156950714167941535345058249346423077973091627827200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (98842044361903543531033810680165393502323807648316489372889884470513062012255733520892493917693022567078475357083970767672529124673211538986545813913600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1696952988124199293389449361189153977261161784942419818523684176862605602718451909460189085355183146081918525236063818942498733366862136814342320397523 : Int) * (98842044361903543531033810680165393502323807648316489372889884470513062012255733520892493917693022567078475357083970767672529124673211538986545813913600000000000 : Int) = (1696952988124199293389449361189153977261161784942419818523684176862605602718451909460189085355183146081918525236063818942498733366862136814342320397523 : Int) * 1 * 197684088723807087062067621360330787004647615296632978745779768941026124024511467041784987835386045134156950714167941535345058249346423077973091627827200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogP6) / ((1 : Rat) - (q11EdgeS004G023082F02LogY ^ 2)))) = N3.frac (1696952988124199293389449361189153977261161784942419818523684176862605602718451909460189085355183146081918525236063818942498733366862136814342320397523) (98842044361903543531033810680165393502323807648316489372889884470513062012255733520892493917693022567078475357083970767672529124673211538986545813913600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G023082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G023082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G023082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G023082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((364841844545 : Int) * 1099511627776 - (1459367378179 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G023082F02LogUp - q11EdgeS004G023082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1459367378179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1459367378179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1459367378179 : Int) = (1 : Int) * 1099511627776 * (1459367378179 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G023082F02LogUp - q11EdgeS004G023082F02LogDown) / q11EdgeS004G023082F02LogDown) = N3.frac (1) (1459367378179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (98842044361903543531033810680165393502323807648316489372889884470513062012255733520892493917693022567078475357083970767672529124673211538986545813913600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7610837415866572851889603422372735299678933188920369681712521104229505774943691481108722031662362737665042602495465749110784742599837288501964027671347200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((671482210179193119095408300217067181585084460998469447344260071917474776581108926047007746469480816082680316501039413049904088344472274408 : Int) * 98842044361903543531033810680165393502323807648316489372889884470513062012255733520892493917693022567078475357083970767672529124673211538986545813913600000000000 - (1696952988124199293389449361189153977261161784942419818523684176862605602718451909460189085355183146081918525236063818942498733366862136814342320397523 : Int) * 2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375) * (7610837415866572851889603422372735299678933188920369681712521104229505774943691481108722031662362737665042602495465749110784742599837288501964027671347200000000000 : Int) = (2154909161303259714294803416380896648743504603866016588263071961266146926293802162179172702038322634602728401575504157492113960116446460570313697823416051175904393 : Int) * 2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375 * 98842044361903543531033810680165393502323807648316489372889884470513062012255733520892493917693022567078475357083970767672529124673211538986545813913600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogP6) / ((1 : Rat) - (q11EdgeS004G023082F02LogY ^ 2))))) = N3.frac (2154909161303259714294803416380896648743504603866016588263071961266146926293802162179172702038322634602728401575504157492113960116446460570313697823416051175904393) (7610837415866572851889603422372735299678933188920369681712521104229505774943691481108722031662362737665042602495465749110784742599837288501964027671347200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G023082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7610837415866572851889603422372735299678933188920369681712521104229505774943691481108722031662362737665042602495465749110784742599837288501964027671347200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (74324584139322000506734408421608743160927081923050485172973838908491267333434487120202363590452761110010181664994782706160007251951536020526992457728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2154909161303259714294803416380896648743504603866016588263071961266146926293802162179172702038322634602728401575504157492113960116446460570313697823416051175904393 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 7610837415866572851889603422372735299678933188920369681712521104229505774943691481108722031662362737665042602495465749110784742599837288501964027671347200000000000) * (74324584139322000506734408421608743160927081923050485172973838908491267333434487120202363590452761110010181664994782706160007251951536020526992457728000000000000000000000 : Int) = (227115538548198041752946327280075415840261992342125941473780721953290944078918674531139094425852674634254403863617678371662771374006982634113664305538157623496412349188929 : Int) * 7610837415866572851889603422372735299678933188920369681712521104229505774943691481108722031662362737665042602495465749110784742599837288501964027671347200000000000 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogP6) / ((1 : Rat) - (q11EdgeS004G023082F02LogY ^ 2))))) + ((q11EdgeS004G023082F02LogK : Rat) * L2.lo)) = N3.frac (227115538548198041752946327280075415840261992342125941473780721953290944078918674531139094425852674634254403863617678371662771374006982634113664305538157623496412349188929) (74324584139322000506734408421608743160927081923050485172973838908491267333434487120202363590452761110010181664994782706160007251951536020526992457728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (98842044361903543531033810680165393502323807648316489372889884470513062012255733520892493917693022567078475357083970767672529124673211538986545813913600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1522167483173314570377920684474547059935786637784073936342504220845901154988738296221744406332472547533008520499093149822156948519967457700392805534269440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((671482210179193119095408300217067181585084460998469447344260071917474776581108926047007746469480816082680316501039413049904088344472274408 : Int) * 98842044361903543531033810680165393502323807648316489372889884470513062012255733520892493917693022567078475357083970767672529124673211538986545813913600000000000 + (1696952988124199293389449361189153977261161784942419818523684176862605602718451909460189085355183146081918525236063818942498733366862136814342320397523 : Int) * 2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375) * (1522167483173314570377920684474547059935786637784073936342504220845901154988738296221744406332472547533008520499093149822156948519967457700392805534269440000000000 : Int) = (430981832312918094893186021512574370073326863272847100628840922663758857906128684999562859219038350749485321214423922075693557646718253101762093378564953703424587 : Int) * 2371581141694119202108530683759801829869451283128547603813318675931913507114729676941678577195743979700272118073731756513720145825537109375 * 98842044361903543531033810680165393502323807648316489372889884470513062012255733520892493917693022567078475357083970767672529124673211538986545813913600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogP6) / ((1 : Rat) - (q11EdgeS004G023082F02LogY ^ 2))))) = N3.frac (430981832312918094893186021512574370073326863272847100628840922663758857906128684999562859219038350749485321214423922075693557646718253101762093378564953703424587) (1522167483173314570377920684474547059935786637784073936342504220845901154988738296221744406332472547533008520499093149822156948519967457700392805534269440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1522167483173314570377920684474547059935786637784073936342504220845901154988738296221744406332472547533008520499093149822156948519967457700392805534269440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1459367378179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1522167483173314570377920684474547059935786637784073936342504220845901154988738296221744406332472547533008520499093149822156948519967457700392805534269440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((430981832312918094893186021512574370073326863272847100628840922663758857906128684999562859219038350749485321214423922075693557646718253101762093378564953703424587 : Int) * 1459367378179 + (1 : Int) * 1522167483173314570377920684474547059935786637784073936342504220845901154988738296221744406332472547533008520499093149822156948519967457700392805534269440000000000) * (1522167483173314570377920684474547059935786637784073936342504220845901154988738296221744406332472547533008520499093149822156948519967457700392805534269440000000000 : Int) = (430981832313961127309788807715053141634733416071949078147996363152448252451009692701144522172750494599817433269023761474546916075994726753127677537940313703424587 : Int) * 1522167483173314570377920684474547059935786637784073936342504220845901154988738296221744406332472547533008520499093149822156948519967457700392805534269440000000000 * 1459367378179 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogP6) / ((1 : Rat) - (q11EdgeS004G023082F02LogY ^ 2))))) + ((q11EdgeS004G023082F02LogUp - q11EdgeS004G023082F02LogDown) / q11EdgeS004G023082F02LogDown)) = N3.frac (430981832313961127309788807715053141634733416071949078147996363152448252451009692701144522172750494599817433269023761474546916075994726753127677537940313703424587) (1522167483173314570377920684474547059935786637784073936342504220845901154988738296221744406332472547533008520499093149822156948519967457700392805534269440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G023082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1522167483173314570377920684474547059935786637784073936342504220845901154988738296221744406332472547533008520499093149822156948519967457700392805534269440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (74324584139322000506734408421608743160927081923050485172973838908491267333434487120202363590452761110010181664994782706160007251951536020526992457728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((430981832313961127309788807715053141634733416071949078147996363152448252451009692701144522172750494599817433269023761474546916075994726753127677537940313703424587 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1522167483173314570377920684474547059935786637784073936342504220845901154988738296221744406332472547533008520499093149822156948519967457700392805534269440000000000) * (74324584139322000506734408421608743160927081923050485172973838908491267333434487120202363590452761110010181664994782706160007251951536020526992457728000000000000000000000 : Int) = (227115538550801029275256717630249589188286610410321446783113003078796567269232115798165148448559750848324654380182757481343247845427969315673897009021408272863857643238591 : Int) * 1522167483173314570377920684474547059935786637784073936342504220845901154988738296221744406332472547533008520499093149822156948519967457700392805534269440000000000 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogP6) / ((1 : Rat) - (q11EdgeS004G023082F02LogY ^ 2))))) + ((q11EdgeS004G023082F02LogUp - q11EdgeS004G023082F02LogDown) / q11EdgeS004G023082F02LogDown)) + ((q11EdgeS004G023082F02LogK : Rat) * L2.hi)) = N3.frac (227115538550801029275256717630249589188286610410321446783113003078796567269232115798165148448559750848324654380182757481343247845427969315673897009021408272863857643238591) (74324584139322000506734408421608743160927081923050485172973838908491267333434487120202363590452761110010181664994782706160007251951536020526992457728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (74324584139322000506734408421608743160927081923050485172973838908491267333434487120202363590452761110010181664994782706160007251951536020526992457728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3359805888913 : Int) * 74324584139322000506734408421608743160927081923050485172973838908491267333434487120202363590452761110010181664994782706160007251951536020526992457728000000000000000000000 ≤ (227115538548198041752946327280075415840261992342125941473780721953290944078918674531139094425852674634254403863617678371662771374006982634113664305538157623496412349188929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48289769731393221910198529275234108745931805073854622113816057423884675515347628175077102519370048744366764979760019220196738182048758439018683920940086552827438148091904 rfl
  have hInt114 : (227115538548198041752946327280075415840261992342125941473780721953290944078918674531139094425852674634254403863617678371662771374006982634113664305538157623496412349188929 : Int) * 1099511627776 < ((3359805888913 : Int)+1) * 74324584139322000506734408421608743160927081923050485172973838908491267333434487120202363590452761110010181664994782706160007251951536020526992457728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26034814407928778596535879146374634414995276849195863059157781484606591818086858945125261071082712365643416685234763485963269069902777581508308536787913447172561851908095 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogP6) / ((1 : Rat) - (q11EdgeS004G023082F02LogY ^ 2))))) + ((q11EdgeS004G023082F02LogK : Rat) * L2.lo))) = N3.frac (3359805888913) 1099511627776 := root129_rdn_cert (3359805888913 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (74324584139322000506734408421608743160927081923050485172973838908491267333434487120202363590452761110010181664994782706160007251951536020526992457728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3359805888953 : Int)-1) * 74324584139322000506734408421608743160927081923050485172973838908491267333434487120202363590452761110010181664994782706160007251951536020526992457728000000000000000000000 < (227115538550801029275256717630249589188286610410321446783113003078796567269232115798165148448559750848324654380182757481343247845427969315673897009021408272863857643238591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11646036033949612385524583834236691752116227745672524335765445015551292671391163595955156657784945338544664167957018019314265366246876834684044707356886556002270750703615 rfl
  have hInt118 : (227115538550801029275256717630249589188286610410321446783113003078796567269232115798165148448559750848324654380182757481343247845427969315673897009021408272863857643238591 : Int) * 1099511627776 ≤ (3359805888953 : Int) * 74324584139322000506734408421608743160927081923050485172973838908491267333434487120202363590452761110010181664994782706160007251951536020526992457728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62678548105372388121209824587372051408810854177377960837208393892939974662043323524247206932667815771465517497037764686845741885704659185842947750371113443997729249296384 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogP6) / ((1 : Rat) - (q11EdgeS004G023082F02LogY ^ 2))))) + ((q11EdgeS004G023082F02LogUp - q11EdgeS004G023082F02LogDown) / q11EdgeS004G023082F02LogDown)) + ((q11EdgeS004G023082F02LogK : Rat) * L2.hi))) = N3.frac (3359805888953) 1099511627776 := root129_rup_cert (3359805888953 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G023082F02LogPositive.lo = N3.frac (3359805888913) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G023082F02LogPositive.hi = N3.frac (3359805888953) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3359805888913 : Int) * 1099511627776 = (3359805888913 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogP6) / ((1 : Rat) - (q11EdgeS004G023082F02LogY ^ 2))))) + ((q11EdgeS004G023082F02LogK : Rat) * L2.lo))) = q11EdgeS004G023082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3359805888953 : Int) * 1099511627776 = (3359805888953 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082F02LogY * q11EdgeS004G023082F02LogP6) / ((1 : Rat) - (q11EdgeS004G023082F02LogY ^ 2))))) + ((q11EdgeS004G023082F02LogUp - q11EdgeS004G023082F02LogDown) / q11EdgeS004G023082F02LogDown)) + ((q11EdgeS004G023082F02LogK : Rat) * L2.hi))) = q11EdgeS004G023082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G023082F02LogValue : QI := ⟨((3359805888913 : Rat) / 1099511627776), ((3359805888953 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082F02LogValue_exact : logI q11EdgeS004G023082F02LogArgument = q11EdgeS004G023082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082F02LogArgument q11EdgeS004G023082F02LogK q11EdgeS004G023082F02LogPositive q11EdgeS004G023082F02LogValue q11EdgeS004G023082F02LogK_exact q11EdgeS004G023082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F02LogArgument = N3.frac (2832209851528566506698376195175106278163001) (133364622173725147400178332603100025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt7 : (0 : Int) * 133364622173725147400178332603100025000000 < (2832209851528566506698376195175106278163001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2832209851528566506698376195175106278163000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082F02LogPositive.lo = N3.frac (3359805888913) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G023082F02LogPositive.hi = N3.frac (3359805888953) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G023082F02LogValue.lo = N3.frac (3359805888913) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G023082F02LogValue.hi = N3.frac (3359805888953) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3359805888913 : Int) * 1099511627776 = (3359805888913 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G023082F02LogPositive.lo = q11EdgeS004G023082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3359805888953 : Int) * 1099511627776 = (3359805888953 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G023082F02LogPositive.hi = q11EdgeS004G023082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082F02AtanMagnitude : Rat := ((1657063812697692956501 : Rat) / 293852636837500000000)
def q11EdgeS004G023082F02AtanReduced : Rat := ((293852636837500000000 : Rat) / 1657063812697692956501)
def q11EdgeS004G023082F02AtanRatio : Rat := ((-28332545020452526853 : Rat) / 407182816919310107412)
def q11EdgeS004G023082F02AtanDown : Rat := ((-76506083755 : Rat) / 1099511627776)
def q11EdgeS004G023082F02AtanUp : Rat := ((-38253041877 : Rat) / 549755813888)
def q11EdgeS004G023082F02AtanIndex : Nat := 1
theorem q11EdgeS004G023082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082F02AtanArgument = q11EdgeS004G023082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082F02AtanArgument = N3.frac (1657063812697692956501) (293852636837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (0 : Int) * 293852636837500000000 ≤ (1657063812697692956501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1657063812697692956501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082F02AtanMagnitude = N3.frac (1657063812697692956501) (293852636837500000000) := rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1657063812697692956501 : Int) * 293852636837500000000 = (1657063812697692956501 : Int) * 293852636837500000000 := rfl
  have hBridge11 : q11EdgeS004G023082F02AtanArgument = q11EdgeS004G023082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082F02AtanMagnitude = q11EdgeS004G023082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G023082F02AtanMagnitude = N3.frac (1657063812697692956501) (293852636837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (1 : Int) * 293852636837500000000 < (1657063812697692956501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1363211175860192956500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1657063812697692956501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1657063812697692956501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293852636837500000000 * (1657063812697692956501 : Int) = (293852636837500000000 : Int) * 1 * (1657063812697692956501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082F02AtanMagnitude) = N3.frac (293852636837500000000) (1657063812697692956501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082F02AtanReduced = N3.frac (293852636837500000000) (1657063812697692956501) := rfl
  have hInt14 : (1657063812697692956501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1657063812697692956501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293852636837500000000 : Int) * 1657063812697692956501 = (293852636837500000000 : Int) * 1657063812697692956501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082F02AtanMagnitude) = q11EdgeS004G023082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082F02AtanIndex_exact : atIdx q11EdgeS004G023082F02AtanReduced = q11EdgeS004G023082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G023082F02AtanReduced = N3.frac (293852636837500000000) (1657063812697692956501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1657063812697692956501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1657063812697692956500 rfl
  have hInt12 : (1 : Int) * 1657063812697692956501 ≤ (293852636837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 693757282002307043499 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1657063812697692956501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1657063812697692956500 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (293852636837500000000 : Int) * 8 < (3 : Int) * 1657063812697692956501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2620370343393078869502 rfl
  have hBridge25 : q11EdgeS004G023082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G023082F02AtanIndex]
theorem q11EdgeS004G023082F02AtanRatio_exact : (q11EdgeS004G023082F02AtanReduced - (q11EdgeS004G023082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082F02AtanReduced * ((q11EdgeS004G023082F02AtanIndex : Rat) / 4)) = q11EdgeS004G023082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G023082F02AtanReduced = N3.frac (293852636837500000000) (1657063812697692956501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G023082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G023082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G023082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1657063812697692956501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6628255250790771826004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293852636837500000000 : Int) * 4 - (1 : Int) * 1657063812697692956501) * (6628255250790771826004 : Int) = (-481653265347692956501 : Int) * 1657063812697692956501 * 4 := rfl
  have hBridge16 : (q11EdgeS004G023082F02AtanReduced - ((q11EdgeS004G023082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-481653265347692956501) (6628255250790771826004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1657063812697692956501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1657063812697692956501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293852636837500000000 : Int) * (1 : Int) * (1657063812697692956501 : Int) = (73463159209375000000 : Int) * 1657063812697692956501 * 4 := rfl
  have hBridge22 : (q11EdgeS004G023082F02AtanReduced * ((q11EdgeS004G023082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (73463159209375000000) (1657063812697692956501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1657063812697692956501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1657063812697692956501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1657063812697692956501 + (73463159209375000000 : Int) * 1) * (1657063812697692956501 : Int) = (1730526971907067956501 : Int) * 1 * 1657063812697692956501 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082F02AtanReduced * ((q11EdgeS004G023082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1730526971907067956501) (1657063812697692956501) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6628255250790771826004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1657063812697692956501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (407182816919310107412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1730526971907067956501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-481653265347692956501 : Int) * 1657063812697692956501 * (407182816919310107412 : Int) = (-28332545020452526853 : Int) * 6628255250790771826004 * (1730526971907067956501 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082F02AtanReduced - ((q11EdgeS004G023082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082F02AtanReduced * ((q11EdgeS004G023082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-28332545020452526853) (407182816919310107412) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082F02AtanRatio = N3.frac (-28332545020452526853) (407182816919310107412) := rfl
  have hInt35 : (407182816919310107412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (407182816919310107412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-28332545020452526853 : Int) * 407182816919310107412 = (-28332545020452526853 : Int) * 407182816919310107412 := rfl
  have hBridge38 : ((q11EdgeS004G023082F02AtanReduced - ((q11EdgeS004G023082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082F02AtanReduced * ((q11EdgeS004G023082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082F02AtanDown_exact : rdn q11EdgeS004G023082F02AtanRatio = q11EdgeS004G023082F02AtanDown := by
  have hBridge1 : q11EdgeS004G023082F02AtanRatio = N3.frac (-28332545020452526853) (407182816919310107412) := rfl
  have hInt2 : 0 < (407182816919310107412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-76506083755 : Int) * 407182816919310107412 ≤ (-28332545020452526853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351009142206137623132 rfl
  have hInt4 : (-28332545020452526853 : Int) * 1099511627776 < ((-76506083755 : Int)+1) * 407182816919310107412 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56173674713172484279 rfl
  have hBridge5 : (rdn q11EdgeS004G023082F02AtanRatio) = N3.frac (-76506083755) 1099511627776 := root129_rdn_cert (-76506083755 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76506083755 : Int) * 1099511627776 = (-76506083755 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082F02AtanRatio) = q11EdgeS004G023082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082F02AtanUp_exact : rup q11EdgeS004G023082F02AtanRatio = q11EdgeS004G023082F02AtanUp := by
  have hBridge1 : q11EdgeS004G023082F02AtanRatio = N3.frac (-28332545020452526853) (407182816919310107412) := rfl
  have hInt2 : 0 < (407182816919310107412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-76506083754 : Int)-1) * 407182816919310107412 < (-28332545020452526853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351009142206137623131 rfl
  have hInt4 : (-28332545020452526853 : Int) * 1099511627776 ≤ (-76506083754 : Int) * 407182816919310107412 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56173674713172484280 rfl
  have hBridge5 : (rup q11EdgeS004G023082F02AtanRatio) = N3.frac (-76506083754) 1099511627776 := root129_rup_cert (-76506083754 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082F02AtanUp = N3.frac (-38253041877) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76506083754 : Int) * 549755813888 = (-38253041877 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082F02AtanRatio) = q11EdgeS004G023082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082F02AtanH0 : Rat := ((1786619490747499172595335321597168328643287499854655998170146151472270557422886985492196826363470858822254611520308311144793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G023082F02AtanH1 : Rat := ((491984587487533846056592969789789566704530209100712766072095537248342177962637459107062803913434591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G023082F02AtanH2 : Rat := ((1220206453917884364474866455124975591671232842196940798982655870095934354893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G023082F02AtanH3 : Rat := ((144145963726214525239814904296199010374859102605199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G023082F02AtanH4 : Rat := ((13245505388097177247667711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G023082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082F02AtanP1 : Rat := ((5853180851527074900025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G023082F02AtanP2 : Rat := ((34259726080683213625015946792786363745000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G023082F02AtanP3 : Rat := ((200528372674017708685945624242273007200996897295111364015437515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G023082F02AtanP4 : Rat := ((1173728831123445589694807126362838114483142409007381076489805349952941407979681250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G023082F02AtanP5 : Rat := ((6870047119217007549062898198787218966095025351774474624345298011439851433069805622935715752202880664072265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G023082F02AtanP6 : Rat := ((40211628247289732098225742241905738826453946648168213093739688401421814726787585418845578622327987397080099835968441888672119140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G023082F02AtanH6_exact : hsum (-q11EdgeS004G023082F02AtanDown ^ 2) 6 0 = q11EdgeS004G023082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76506083755 : Int) * (-76506083755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02AtanDown ^ 2) = (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) := pow_two q11EdgeS004G023082F02AtanDown
  have hBridge8 : (q11EdgeS004G023082F02AtanDown ^ 2) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F02AtanDown ^ 2)) = N3.frac (-5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082F02AtanH5_exact : hsum (-q11EdgeS004G023082F02AtanDown ^ 2) 5 1 = q11EdgeS004G023082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76506083755 : Int) * (-76506083755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02AtanDown ^ 2) = (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) := pow_two q11EdgeS004G023082F02AtanDown
  have hBridge8 : (q11EdgeS004G023082F02AtanDown ^ 2) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F02AtanDown ^ 2)) = N3.frac (-5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5853180851527074900025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH6)) = q11EdgeS004G023082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F02AtanDown ^ 2) 5 0 q11EdgeS004G023082F02AtanH6 q11EdgeS004G023082F02AtanH5 q11EdgeS004G023082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d93e6000c3e4320b : q11EdgeS004G023082F02AtanH4 = N3.frac (13245505388097177247667711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanH4_exact : hsum (-q11EdgeS004G023082F02AtanDown ^ 2) 4 2 = q11EdgeS004G023082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76506083755 : Int) * (-76506083755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02AtanDown ^ 2) = (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) := pow_two q11EdgeS004G023082F02AtanDown
  have hBridge8 : (q11EdgeS004G023082F02AtanDown ^ 2) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F02AtanDown ^ 2)) = N3.frac (-5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F02AtanH4 = N3.frac (13245505388097177247667711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d93e6000c3e4320b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5853180851527074900025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5853180851527074900025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH5) = N3.frac (-5853180851527074900025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5853180851527074900025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13245505388097177247667711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH5)) = N3.frac (13245505388097177247667711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13245505388097177247667711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13245505388097177247667711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH5)) = q11EdgeS004G023082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F02AtanDown ^ 2) 4 1 q11EdgeS004G023082F02AtanH5 q11EdgeS004G023082F02AtanH4 q11EdgeS004G023082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_608da5c36183abff : q11EdgeS004G023082F02AtanH3 = N3.frac (144145963726214525239814904296199010374859102605199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanH3_exact : hsum (-q11EdgeS004G023082F02AtanDown ^ 2) 3 3 = q11EdgeS004G023082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76506083755 : Int) * (-76506083755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02AtanDown ^ 2) = (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) := pow_two q11EdgeS004G023082F02AtanDown
  have hBridge8 : (q11EdgeS004G023082F02AtanDown ^ 2) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F02AtanDown ^ 2)) = N3.frac (-5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F02AtanH3 = N3.frac (144145963726214525239814904296199010374859102605199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_608da5c36183abff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F02AtanH4 = N3.frac (13245505388097177247667711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d93e6000c3e4320b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5853180851527074900025 : Int) * (13245505388097177247667711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-77528338506409094621413448959001224439745592775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH4) = N3.frac (-77528338506409094621413448959001224439745592775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-77528338506409094621413448959001224439745592775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144145963726214525239814904296199010374859102605199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH4)) = N3.frac (144145963726214525239814904296199010374859102605199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144145963726214525239814904296199010374859102605199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144145963726214525239814904296199010374859102605199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH4)) = q11EdgeS004G023082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F02AtanDown ^ 2) 3 2 q11EdgeS004G023082F02AtanH4 q11EdgeS004G023082F02AtanH3 q11EdgeS004G023082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_039c05b1b592ab72 : q11EdgeS004G023082F02AtanH2 = N3.frac (1220206453917884364474866455124975591671232842196940798982655870095934354893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanH2_exact : hsum (-q11EdgeS004G023082F02AtanDown ^ 2) 2 4 = q11EdgeS004G023082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76506083755 : Int) * (-76506083755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02AtanDown ^ 2) = (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) := pow_two q11EdgeS004G023082F02AtanDown
  have hBridge8 : (q11EdgeS004G023082F02AtanDown ^ 2) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F02AtanDown ^ 2)) = N3.frac (-5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F02AtanH2 = N3.frac (1220206453917884364474866455124975591671232842196940798982655870095934354893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_039c05b1b592ab72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F02AtanH3 = N3.frac (144145963726214525239814904296199010374859102605199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_608da5c36183abff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5853180851527074900025 : Int) * (144145963726214525239814904296199010374859102605199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-843712394707195185271742577973387959442699667572627799123445479970229975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH3) = N3.frac (-843712394707195185271742577973387959442699667572627799123445479970229975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-843712394707195185271742577973387959442699667572627799123445479970229975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220206453917884364474866455124975591671232842196940798982655870095934354893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH3)) = N3.frac (1220206453917884364474866455124975591671232842196940798982655870095934354893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220206453917884364474866455124975591671232842196940798982655870095934354893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220206453917884364474866455124975591671232842196940798982655870095934354893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH3)) = q11EdgeS004G023082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F02AtanDown ^ 2) 2 3 q11EdgeS004G023082F02AtanH3 q11EdgeS004G023082F02AtanH2 q11EdgeS004G023082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_df999a52f0e3d8c7 : q11EdgeS004G023082F02AtanH1 = N3.frac (491984587487533846056592969789789566704530209100712766072095537248342177962637459107062803913434591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanH1_exact : hsum (-q11EdgeS004G023082F02AtanDown ^ 2) 1 5 = q11EdgeS004G023082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76506083755 : Int) * (-76506083755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02AtanDown ^ 2) = (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) := pow_two q11EdgeS004G023082F02AtanDown
  have hBridge8 : (q11EdgeS004G023082F02AtanDown ^ 2) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F02AtanDown ^ 2)) = N3.frac (-5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F02AtanH1 = N3.frac (491984587487533846056592969789789566704530209100712766072095537248342177962637459107062803913434591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df999a52f0e3d8c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F02AtanH2 = N3.frac (1220206453917884364474866455124975591671232842196940798982655870095934354893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_039c05b1b592ab72
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5853180851527074900025 : Int) * (1220206453917884364474866455124975591671232842196940798982655870095934354893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1428417810196382976657044335376971768694535563674023785671074158590578692690507948241438168914465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH2) = N3.frac (-1428417810196382976657044335376971768694535563674023785671074158590578692690507948241438168914465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1428417810196382976657044335376971768694535563674023785671074158590578692690507948241438168914465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491984587487533846056592969789789566704530209100712766072095537248342177962637459107062803913434591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH2)) = N3.frac (491984587487533846056592969789789566704530209100712766072095537248342177962637459107062803913434591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491984587487533846056592969789789566704530209100712766072095537248342177962637459107062803913434591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491984587487533846056592969789789566704530209100712766072095537248342177962637459107062803913434591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH2)) = q11EdgeS004G023082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F02AtanDown ^ 2) 1 4 q11EdgeS004G023082F02AtanH2 q11EdgeS004G023082F02AtanH1 q11EdgeS004G023082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0b56775b7c81857a : q11EdgeS004G023082F02AtanH0 = N3.frac (1786619490747499172595335321597168328643287499854655998170146151472270557422886985492196826363470858822254611520308311144793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanH0_exact : hsum (-q11EdgeS004G023082F02AtanDown ^ 2) 0 6 = q11EdgeS004G023082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76506083755 : Int) * (-76506083755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F02AtanDown ^ 2) = (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) := pow_two q11EdgeS004G023082F02AtanDown
  have hBridge8 : (q11EdgeS004G023082F02AtanDown ^ 2) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F02AtanDown ^ 2)) = N3.frac (-5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F02AtanH0 = N3.frac (1786619490747499172595335321597168328643287499854655998170146151472270557422886985492196826363470858822254611520308311144793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b56775b7c81857a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F02AtanH1 = N3.frac (491984587487533846056592969789789566704530209100712766072095537248342177962637459107062803913434591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df999a52f0e3d8c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5853180851527074900025 : Int) * (491984587487533846056592969789789566704530209100712766072095537248342177962637459107062803913434591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2879674766728480036216664600918900267198614575995896221500782610398244634783962386147403459664658362826286656805701764775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH1) = N3.frac (-2879674766728480036216664600918900267198614575995896221500782610398244634783962386147403459664658362826286656805701764775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2879674766728480036216664600918900267198614575995896221500782610398244634783962386147403459664658362826286656805701764775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786619490747499172595335321597168328643287499854655998170146151472270557422886985492196826363470858822254611520308311144793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH1)) = N3.frac (1786619490747499172595335321597168328643287499854655998170146151472270557422886985492196826363470858822254611520308311144793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786619490747499172595335321597168328643287499854655998170146151472270557422886985492196826363470858822254611520308311144793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786619490747499172595335321597168328643287499854655998170146151472270557422886985492196826363470858822254611520308311144793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082F02AtanDown ^ 2)) * q11EdgeS004G023082F02AtanH1)) = q11EdgeS004G023082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F02AtanDown ^ 2) 0 5 q11EdgeS004G023082F02AtanH1 q11EdgeS004G023082F02AtanH0 q11EdgeS004G023082F02AtanH1_exact hBridge33
theorem q11EdgeS004G023082F02AtanP0_exact : (q11EdgeS004G023082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G023082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_20f4ec999cc80157 : q11EdgeS004G023082F02AtanP1 = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanP1_exact : (q11EdgeS004G023082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G023082F02AtanP1 = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20f4ec999cc80157
  have hBridge2 : q11EdgeS004G023082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76506083755 : Int) * (-76506083755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F02AtanDown ^ 2) = (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) := pow_two q11EdgeS004G023082F02AtanDown
  have hBridge10 : (q11EdgeS004G023082F02AtanDown ^ 2) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5853180851527074900025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F02AtanP0 * (q11EdgeS004G023082F02AtanDown ^ 2)) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5853180851527074900025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5853180851527074900025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F02AtanP0 * (q11EdgeS004G023082F02AtanDown ^ 2)) = q11EdgeS004G023082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F02AtanDown ^ 2) 0 q11EdgeS004G023082F02AtanP0 q11EdgeS004G023082F02AtanP1 q11EdgeS004G023082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6cad9087e0303b07 : q11EdgeS004G023082F02AtanP2 = N3.frac (34259726080683213625015946792786363745000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanP2_exact : (q11EdgeS004G023082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G023082F02AtanP2 = N3.frac (34259726080683213625015946792786363745000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6cad9087e0303b07
  have hBridge2 : q11EdgeS004G023082F02AtanP1 = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20f4ec999cc80157
  have hBridge3 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76506083755 : Int) * (-76506083755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F02AtanDown ^ 2) = (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) := pow_two q11EdgeS004G023082F02AtanDown
  have hBridge10 : (q11EdgeS004G023082F02AtanDown ^ 2) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5853180851527074900025 : Int) * (5853180851527074900025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (34259726080683213625015946792786363745000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F02AtanP1 * (q11EdgeS004G023082F02AtanDown ^ 2)) = N3.frac (34259726080683213625015946792786363745000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34259726080683213625015946792786363745000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (34259726080683213625015946792786363745000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F02AtanP1 * (q11EdgeS004G023082F02AtanDown ^ 2)) = q11EdgeS004G023082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F02AtanDown ^ 2) 1 q11EdgeS004G023082F02AtanP1 q11EdgeS004G023082F02AtanP2 q11EdgeS004G023082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0aa2bd1356d666d0 : q11EdgeS004G023082F02AtanP3 = N3.frac (200528372674017708685945624242273007200996897295111364015437515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanP3_exact : (q11EdgeS004G023082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G023082F02AtanP3 = N3.frac (200528372674017708685945624242273007200996897295111364015437515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0aa2bd1356d666d0
  have hBridge2 : q11EdgeS004G023082F02AtanP2 = N3.frac (34259726080683213625015946792786363745000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6cad9087e0303b07
  have hBridge3 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76506083755 : Int) * (-76506083755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F02AtanDown ^ 2) = (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) := pow_two q11EdgeS004G023082F02AtanDown
  have hBridge10 : (q11EdgeS004G023082F02AtanDown ^ 2) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34259726080683213625015946792786363745000625 : Int) * (5853180851527074900025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (200528372674017708685945624242273007200996897295111364015437515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F02AtanP2 * (q11EdgeS004G023082F02AtanDown ^ 2)) = N3.frac (200528372674017708685945624242273007200996897295111364015437515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200528372674017708685945624242273007200996897295111364015437515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (200528372674017708685945624242273007200996897295111364015437515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F02AtanP2 * (q11EdgeS004G023082F02AtanDown ^ 2)) = q11EdgeS004G023082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F02AtanDown ^ 2) 2 q11EdgeS004G023082F02AtanP2 q11EdgeS004G023082F02AtanP3 q11EdgeS004G023082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6ffa79fe1d9e4d63 : q11EdgeS004G023082F02AtanP4 = N3.frac (1173728831123445589694807126362838114483142409007381076489805349952941407979681250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanP4_exact : (q11EdgeS004G023082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G023082F02AtanP4 = N3.frac (1173728831123445589694807126362838114483142409007381076489805349952941407979681250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6ffa79fe1d9e4d63
  have hBridge2 : q11EdgeS004G023082F02AtanP3 = N3.frac (200528372674017708685945624242273007200996897295111364015437515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0aa2bd1356d666d0
  have hBridge3 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76506083755 : Int) * (-76506083755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F02AtanDown ^ 2) = (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) := pow_two q11EdgeS004G023082F02AtanDown
  have hBridge10 : (q11EdgeS004G023082F02AtanDown ^ 2) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200528372674017708685945624242273007200996897295111364015437515625 : Int) * (5853180851527074900025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1173728831123445589694807126362838114483142409007381076489805349952941407979681250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F02AtanP3 * (q11EdgeS004G023082F02AtanDown ^ 2)) = N3.frac (1173728831123445589694807126362838114483142409007381076489805349952941407979681250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1173728831123445589694807126362838114483142409007381076489805349952941407979681250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1173728831123445589694807126362838114483142409007381076489805349952941407979681250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F02AtanP3 * (q11EdgeS004G023082F02AtanDown ^ 2)) = q11EdgeS004G023082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F02AtanDown ^ 2) 3 q11EdgeS004G023082F02AtanP3 q11EdgeS004G023082F02AtanP4 q11EdgeS004G023082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e465bdfebbf11e5e : q11EdgeS004G023082F02AtanP5 = N3.frac (6870047119217007549062898198787218966095025351774474624345298011439851433069805622935715752202880664072265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanP5_exact : (q11EdgeS004G023082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G023082F02AtanP5 = N3.frac (6870047119217007549062898198787218966095025351774474624345298011439851433069805622935715752202880664072265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e465bdfebbf11e5e
  have hBridge2 : q11EdgeS004G023082F02AtanP4 = N3.frac (1173728831123445589694807126362838114483142409007381076489805349952941407979681250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6ffa79fe1d9e4d63
  have hBridge3 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76506083755 : Int) * (-76506083755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F02AtanDown ^ 2) = (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) := pow_two q11EdgeS004G023082F02AtanDown
  have hBridge10 : (q11EdgeS004G023082F02AtanDown ^ 2) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1173728831123445589694807126362838114483142409007381076489805349952941407979681250390625 : Int) * (5853180851527074900025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6870047119217007549062898198787218966095025351774474624345298011439851433069805622935715752202880664072265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F02AtanP4 * (q11EdgeS004G023082F02AtanDown ^ 2)) = N3.frac (6870047119217007549062898198787218966095025351774474624345298011439851433069805622935715752202880664072265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6870047119217007549062898198787218966095025351774474624345298011439851433069805622935715752202880664072265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6870047119217007549062898198787218966095025351774474624345298011439851433069805622935715752202880664072265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F02AtanP4 * (q11EdgeS004G023082F02AtanDown ^ 2)) = q11EdgeS004G023082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F02AtanDown ^ 2) 4 q11EdgeS004G023082F02AtanP4 q11EdgeS004G023082F02AtanP5 q11EdgeS004G023082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dae0ca2066ad63a4 : q11EdgeS004G023082F02AtanP6 = N3.frac (40211628247289732098225742241905738826453946648168213093739688401421814726787585418845578622327987397080099835968441888672119140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanP6_exact : (q11EdgeS004G023082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G023082F02AtanP6 = N3.frac (40211628247289732098225742241905738826453946648168213093739688401421814726787585418845578622327987397080099835968441888672119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dae0ca2066ad63a4
  have hBridge2 : q11EdgeS004G023082F02AtanP5 = N3.frac (6870047119217007549062898198787218966095025351774474624345298011439851433069805622935715752202880664072265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e465bdfebbf11e5e
  have hBridge3 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76506083755 : Int) * (-76506083755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5853180851527074900025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F02AtanDown ^ 2) = (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanDown) := pow_two q11EdgeS004G023082F02AtanDown
  have hBridge10 : (q11EdgeS004G023082F02AtanDown ^ 2) = N3.frac (5853180851527074900025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6870047119217007549062898198787218966095025351774474624345298011439851433069805622935715752202880664072265625 : Int) * (5853180851527074900025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (40211628247289732098225742241905738826453946648168213093739688401421814726787585418845578622327987397080099835968441888672119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F02AtanP5 * (q11EdgeS004G023082F02AtanDown ^ 2)) = N3.frac (40211628247289732098225742241905738826453946648168213093739688401421814726787585418845578622327987397080099835968441888672119140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40211628247289732098225742241905738826453946648168213093739688401421814726787585418845578622327987397080099835968441888672119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (40211628247289732098225742241905738826453946648168213093739688401421814726787585418845578622327987397080099835968441888672119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F02AtanP5 * (q11EdgeS004G023082F02AtanDown ^ 2)) = q11EdgeS004G023082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F02AtanDown ^ 2) 5 q11EdgeS004G023082F02AtanP5 q11EdgeS004G023082F02AtanP6 q11EdgeS004G023082F02AtanP5_exact hBridge19
def q11EdgeS004G023082F02AtanSeries : QI := ⟨((-2148181857989153154521096705906211506990738423172425436200627008627692668876394833400541435403550328629490106174346730845195316696460860257136475703336334846295 : Rat) / (9009 * 2 ^ 520)), ((-2148181857961025057893500655561770115045987109117187611561660329258066530053063788009240026550901813241592528116319452132661719243155702607289437032117923681961 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G023082F02AtanShifted : QI := ⟨((2587874513945443150245104010712094628574790176046692073244110137893688507393823351050904693819251332715060962495474354049042400970480885606236354310876494715519403620161097149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2587874513958855671936159791344379772840452969375054583988847296663590344388264272212129043504862103303682921161678006811609949685419530349156023777423439528504575615741129283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G023082F02AtanPositive : QI := ⟨((20573498464501641258036808836521018684088979844556871973898935030009026809796437380396476904195025248182993904836175087598619265774312565057947748201191504614980344116404882877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20573498464515053779801589557119644683622014702832034086549471509260933573512015731395646427310160301433974314156788916740617659832514181500172513328293153193009107874616635971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G023082F02AtanValue : QI := ⟨((767067453567 : Rat) / 549755813888), ((5992714481 : Rat) / 4294967296)⟩
private theorem root158SharedFracBridge_09cc1d57548a3d83 : q11EdgeS004G023082F02AtanSeries.lo = N3.frac (-2148181857989153154521096705906211506990738423172425436200627008627692668876394833400541435403550328629490106174346730845195316696460860257136475703336334846295) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd57f782455ff261 : q11EdgeS004G023082F02AtanSeries.hi = N3.frac (-2148181857961025057893500655561770115045987109117187611561660329258066530053063788009240026550901813241592528116319452132661719243155702607289437032117923681961) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanSeries_exact : atser q11EdgeS004G023082F02AtanRatio = q11EdgeS004G023082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082F02AtanRatio q11EdgeS004G023082F02AtanDown q11EdgeS004G023082F02AtanUp q11EdgeS004G023082F02AtanH0 q11EdgeS004G023082F02AtanP6 q11EdgeS004G023082F02AtanSeries
    q11EdgeS004G023082F02AtanDown_exact q11EdgeS004G023082F02AtanUp_exact q11EdgeS004G023082F02AtanH0_exact q11EdgeS004G023082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F02AtanDown = N3.frac (-76506083755) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082F02AtanUp = N3.frac (-38253041877) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G023082F02AtanH0 = N3.frac (1786619490747499172595335321597168328643287499854655998170146151472270557422886985492196826363470858822254611520308311144793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b56775b7c81857a
  have hBridge7 : q11EdgeS004G023082F02AtanP6 = N3.frac (40211628247289732098225742241905738826453946648168213093739688401421814726787585418845578622327987397080099835968441888672119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dae0ca2066ad63a4
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-76506083755 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76506083754 rfl
  have hBridge11 : q11EdgeS004G023082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-76506083755 : Int) * (1786619490747499172595335321597168328643287499854655998170146151472270557422886985492196826363470858822254611520308311144793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-136687260397443619255371924836422820522016718982424862122718328205128447826215928665965480296708893597557191966907695535866133190137715 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanH0) = N3.frac (-136687260397443619255371924836422820522016718982424862122718328205128447826215928665965480296708893597557191966907695535866133190137715) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G023082F02AtanDown) = N3.frac (76506083755) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-76506083755) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (76506083755 : Int) * (40211628247289732098225742241905738826453946648168213093739688401421814726787585418845578622327987397080099835968441888672119140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3076434198612072095658370522856281925471841051915058828278336267006779418571703452148416593491262516881594560494363376671599532705994873046875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G023082F02AtanDown) * q11EdgeS004G023082F02AtanP6) = N3.frac (3076434198612072095658370522856281925471841051915058828278336267006779418571703452148416593491262516881594560494363376671599532705994873046875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3076434198612072095658370522856281925471841051915058828278336267006779418571703452148416593491262516881594560494363376671599532705994873046875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3076434198612072095658370522856281925471841051915058828278336267006779418571703452148416593491262516881594560494363376671599532705994873046875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G023082F02AtanDown) * q11EdgeS004G023082F02AtanP6) / (13 : Rat)) = N3.frac (3076434198612072095658370522856281925471841051915058828278336267006779418571703452148416593491262516881594560494363376671599532705994873046875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-136687260397443619255371924836422820522016718982424862122718328205128447826215928665965480296708893597557191966907695535866133190137715 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3076434198612072095658370522856281925471841051915058828278336267006779418571703452148416593491262516881594560494363376671599532705994873046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2148181857989153154521096705906211506990738423172425436200627008627692668876394833400541435403550328629490106174346730845195316696460860257136475703336334846295 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanH0) - (((-q11EdgeS004G023082F02AtanDown) * q11EdgeS004G023082F02AtanP6) / (13 : Rat))) = N3.frac (-2148181857989153154521096705906211506990738423172425436200627008627692668876394833400541435403550328629490106174346730845195316696460860257136475703336334846295) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-136687260397443619255371924836422820522016718982424862122718328205128447826215928665965480296708893597557191966907695535866133190137715 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3076434198612072095658370522856281925471841051915058828278336267006779418571703452148416593491262516881594560494363376671599532705994873046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2148181857989148890583297429574286924489193744365676732228929054356156675102328762004267295022565650924091527284498332955134471508820793420184145194442291877545 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanH0) + (((-q11EdgeS004G023082F02AtanDown) * q11EdgeS004G023082F02AtanP6) / (13 : Rat))) = N3.frac (-2148181857989148890583297429574286924489193744365676732228929054356156675102328762004267295022565650924091527284498332955134471508820793420184145194442291877545) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-38253041877 : Int) * 1099511627776 - (-76506083755 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G023082F02AtanUp - q11EdgeS004G023082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-2148181857989148890583297429574286924489193744365676732228929054356156675102328762004267295022565650924091527284498332955134471508820793420184145194442291877545 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2148181857961025057893500655561770115045987109117187611561660329258066530053063788009240026550901813241592528116319452132661719243155702607289437032117923681961 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanH0) + (((-q11EdgeS004G023082F02AtanDown) * q11EdgeS004G023082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G023082F02AtanUp - q11EdgeS004G023082F02AtanDown)) = N3.frac (-2148181857961025057893500655561770115045987109117187611561660329258066530053063788009240026550901813241592528116319452132661719243155702607289437032117923681961) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G023082F02AtanSeries.lo = N3.frac (-2148181857989153154521096705906211506990738423172425436200627008627692668876394833400541435403550328629490106174346730845195316696460860257136475703336334846295) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09cc1d57548a3d83
  have hBridge53 : q11EdgeS004G023082F02AtanSeries.hi = N3.frac (-2148181857961025057893500655561770115045987109117187611561660329258066530053063788009240026550901813241592528116319452132661719243155702607289437032117923681961) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd57f782455ff261
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-2148181857989153154521096705906211506990738423172425436200627008627692668876394833400541435403550328629490106174346730845195316696460860257136475703336334846295 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2148181857989153154521096705906211506990738423172425436200627008627692668876394833400541435403550328629490106174346730845195316696460860257136475703336334846295 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanH0) - (((-q11EdgeS004G023082F02AtanDown) * q11EdgeS004G023082F02AtanP6) / (13 : Rat))) = q11EdgeS004G023082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-2148181857961025057893500655561770115045987109117187611561660329258066530053063788009240026550901813241592528116319452132661719243155702607289437032117923681961 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2148181857961025057893500655561770115045987109117187611561660329258066530053063788009240026550901813241592528116319452132661719243155702607289437032117923681961 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G023082F02AtanDown * q11EdgeS004G023082F02AtanH0) + (((-q11EdgeS004G023082F02AtanDown) * q11EdgeS004G023082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G023082F02AtanUp - q11EdgeS004G023082F02AtanDown)) = q11EdgeS004G023082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_990d703885d30b40 : q11EdgeS004G023082F02AtanShifted.lo = N3.frac (2587874513945443150245104010712094628574790176046692073244110137893688507393823351050904693819251332715060962495474354049042400970480885606236354310876494715519403620161097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb83b901cfa90121 : q11EdgeS004G023082F02AtanShifted.hi = N3.frac (2587874513958855671936159791344379772840452969375054583988847296663590344388264272212129043504862103303682921161678006811609949685419530349156023777423439528504575615741129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanShifted_exact : atanS q11EdgeS004G023082F02AtanReduced = q11EdgeS004G023082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082F02AtanReduced q11EdgeS004G023082F02AtanRatio q11EdgeS004G023082F02AtanIndex q11EdgeS004G023082F02AtanSeries q11EdgeS004G023082F02AtanShifted
    q11EdgeS004G023082F02AtanIndex_exact q11EdgeS004G023082F02AtanRatio_exact q11EdgeS004G023082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082F02AtanSeries.lo = N3.frac (-2148181857989153154521096705906211506990738423172425436200627008627692668876394833400541435403550328629490106174346730845195316696460860257136475703336334846295) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09cc1d57548a3d83
  have hBridge9 : q11EdgeS004G023082F02AtanSeries.hi = N3.frac (-2148181857961025057893500655561770115045987109117187611561660329258066530053063788009240026550901813241592528116319452132661719243155702607289437032117923681961) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd57f782455ff261
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2148181857989153154521096705906211506990738423172425436200627008627692668876394833400541435403550328629490106174346730845195316696460860257136475703336334846295 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2587874513945443150245104010712094628574790176046692073244110137893688507393823351050904693819251332715060962495474354049042400970480885606236354310876494715519403620161097149 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G023082F02AtanSeries.lo) = N3.frac (2587874513945443150245104010712094628574790176046692073244110137893688507393823351050904693819251332715060962495474354049042400970480885606236354310876494715519403620161097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2148181857961025057893500655561770115045987109117187611561660329258066530053063788009240026550901813241592528116319452132661719243155702607289437032117923681961 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2587874513958855671936159791344379772840452969375054583988847296663590344388264272212129043504862103303682921161678006811609949685419530349156023777423439528504575615741129283 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G023082F02AtanSeries.hi) = N3.frac (2587874513958855671936159791344379772840452969375054583988847296663590344388264272212129043504862103303682921161678006811609949685419530349156023777423439528504575615741129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082F02AtanShifted.lo = N3.frac (2587874513945443150245104010712094628574790176046692073244110137893688507393823351050904693819251332715060962495474354049042400970480885606236354310876494715519403620161097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_990d703885d30b40
  have hBridge21 : q11EdgeS004G023082F02AtanShifted.hi = N3.frac (2587874513958855671936159791344379772840452969375054583988847296663590344388264272212129043504862103303682921161678006811609949685419530349156023777423439528504575615741129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb83b901cfa90121
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2587874513945443150245104010712094628574790176046692073244110137893688507393823351050904693819251332715060962495474354049042400970480885606236354310876494715519403620161097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2587874513945443150245104010712094628574790176046692073244110137893688507393823351050904693819251332715060962495474354049042400970480885606236354310876494715519403620161097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G023082F02AtanSeries.lo) = q11EdgeS004G023082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2587874513958855671936159791344379772840452969375054583988847296663590344388264272212129043504862103303682921161678006811609949685419530349156023777423439528504575615741129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2587874513958855671936159791344379772840452969375054583988847296663590344388264272212129043504862103303682921161678006811609949685419530349156023777423439528504575615741129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G023082F02AtanSeries.hi) = q11EdgeS004G023082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6e0f347094e0c4be : q11EdgeS004G023082F02AtanPositive.lo = N3.frac (20573498464501641258036808836521018684088979844556871973898935030009026809796437380396476904195025248182993904836175087598619265774312565057947748201191504614980344116404882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39524df9fc7658e1 : q11EdgeS004G023082F02AtanPositive.hi = N3.frac (20573498464515053779801589557119644683622014702832034086549471509260933573512015731395646427310160301433974314156788916740617659832514181500172513328293153193009107874616635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F02AtanPositive_exact : atanP q11EdgeS004G023082F02AtanMagnitude = q11EdgeS004G023082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082F02AtanMagnitude q11EdgeS004G023082F02AtanReduced q11EdgeS004G023082F02AtanShifted q11EdgeS004G023082F02AtanPositive
    q11EdgeS004G023082F02AtanReduced_exact q11EdgeS004G023082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F02AtanMagnitude = N3.frac (1657063812697692956501) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (1 : Int) * 293852636837500000000 < (1657063812697692956501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1363211175860192956500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082F02AtanShifted.lo = N3.frac (2587874513945443150245104010712094628574790176046692073244110137893688507393823351050904693819251332715060962495474354049042400970480885606236354310876494715519403620161097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_990d703885d30b40
  have hBridge24 : q11EdgeS004G023082F02AtanShifted.hi = N3.frac (2587874513958855671936159791344379772840452969375054583988847296663590344388264272212129043504862103303682921161678006811609949685419530349156023777423439528504575615741129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb83b901cfa90121
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2587874513958855671936159791344379772840452969375054583988847296663590344388264272212129043504862103303682921161678006811609949685419530349156023777423439528504575615741129283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20573498464501641258036808836521018684088979844556871973898935030009026809796437380396476904195025248182993904836175087598619265774312565057947748201191504614980344116404882877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082F02AtanShifted.hi) = N3.frac (20573498464501641258036808836521018684088979844556871973898935030009026809796437380396476904195025248182993904836175087598619265774312565057947748201191504614980344116404882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2587874513945443150245104010712094628574790176046692073244110137893688507393823351050904693819251332715060962495474354049042400970480885606236354310876494715519403620161097149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20573498464515053779801589557119644683622014702832034086549471509260933573512015731395646427310160301433974314156788916740617659832514181500172513328293153193009107874616635971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082F02AtanShifted.lo) = N3.frac (20573498464515053779801589557119644683622014702832034086549471509260933573512015731395646427310160301433974314156788916740617659832514181500172513328293153193009107874616635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082F02AtanPositive.lo = N3.frac (20573498464501641258036808836521018684088979844556871973898935030009026809796437380396476904195025248182993904836175087598619265774312565057947748201191504614980344116404882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e0f347094e0c4be
  have hBridge46 : q11EdgeS004G023082F02AtanPositive.hi = N3.frac (20573498464515053779801589557119644683622014702832034086549471509260933573512015731395646427310160301433974314156788916740617659832514181500172513328293153193009107874616635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39524df9fc7658e1
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20573498464501641258036808836521018684088979844556871973898935030009026809796437380396476904195025248182993904836175087598619265774312565057947748201191504614980344116404882877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20573498464501641258036808836521018684088979844556871973898935030009026809796437380396476904195025248182993904836175087598619265774312565057947748201191504614980344116404882877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082F02AtanShifted.hi) = q11EdgeS004G023082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20573498464515053779801589557119644683622014702832034086549471509260933573512015731395646427310160301433974314156788916740617659832514181500172513328293153193009107874616635971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20573498464515053779801589557119644683622014702832034086549471509260933573512015731395646427310160301433974314156788916740617659832514181500172513328293153193009107874616635971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082F02AtanShifted.lo) = q11EdgeS004G023082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082F02AtanValue_exact : atanI q11EdgeS004G023082F02AtanArgument = q11EdgeS004G023082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082F02AtanArgument q11EdgeS004G023082F02AtanMagnitude q11EdgeS004G023082F02AtanPositive q11EdgeS004G023082F02AtanValue
    q11EdgeS004G023082F02AtanMagnitude_exact q11EdgeS004G023082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F02AtanArgument = N3.frac (1657063812697692956501) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (0 : Int) * 293852636837500000000 ≤ (1657063812697692956501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1657063812697692956501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082F02AtanPositive.lo = N3.frac (20573498464501641258036808836521018684088979844556871973898935030009026809796437380396476904195025248182993904836175087598619265774312565057947748201191504614980344116404882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e0f347094e0c4be
  have hBridge10 : q11EdgeS004G023082F02AtanPositive.hi = N3.frac (20573498464515053779801589557119644683622014702832034086549471509260933573512015731395646427310160301433974314156788916740617659832514181500172513328293153193009107874616635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39524df9fc7658e1
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1534134907134 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20573498464501641258036808836521018684088979844556871973898935030009026809796437380396476904195025248182993904836175087598619265774312565057947748201191504614980344116404882877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6825515967656606490921146128061751771795282735923032300600613875553272122334038762325920110561960935138221084438639133973003951867867545281325899479388585672957197164899991552 rfl
  have hInt13 : (20573498464501641258036808836521018684088979844556871973898935030009026809796437380396476904195025248182993904836175087598619265774312565057947748201191504614980344116404882877 : Int) * 1099511627776 < ((1534134907134 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7919472025611564562553266861298168609364581360477953043626872092035762563570817770145770020320074340747947984213955205888015180243073207727392453046955606327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G023082F02AtanPositive.lo) = N3.frac (1534134907134) 1099511627776 := root129_rdn_cert (1534134907134 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1534134907136 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20573498464515053779801589557119644683622014702832034086549471509260933573512015731395646427310160301433974314156788916740617659832514181500172513328293153193009107874616635971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6827751612563513730544259034304004298108376830196493098305184432664004032791940614346030641741836179246925567201044490623130597341884156031420707994566182813317128443444330495 rfl
  have hInt17 : (20573498464515053779801589557119644683622014702832034086549471509260933573512015731395646427310160301433974314156788916740617659832514181500172513328293153193009107874616635971 : Int) * 1099511627776 ≤ (1534134907136 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7917236380704657322930153955055916083051487266204492245922301534925030653112915918125659489140199096639243501451549849237888534769056596977297644531778009186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G023082F02AtanPositive.hi) = N3.frac (1534134907136) 1099511627776 := root129_rup_cert (1534134907136 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082F02AtanValue.lo = N3.frac (767067453567) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G023082F02AtanValue.hi = N3.frac (5992714481) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1534134907134 : Int) * 549755813888 = (767067453567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082F02AtanPositive.lo) = q11EdgeS004G023082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1534134907136 : Int) * 4294967296 = (5992714481 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082F02AtanPositive.hi) = q11EdgeS004G023082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082F02 : EV := ⟨⟨((3867987467591 : Rat) / 1099511627776), ((966996866921 : Rat) / 274877906944)⟩, ⟨((3359805888913 : Rat) / 2199023255552), ((3359805888953 : Rat) / 2199023255552)⟩, ⟨((767067453567 : Rat) / 549755813888), ((5992714481 : Rat) / 4294967296)⟩⟩
theorem q11EdgeS004G023082F02AtU_exact : edge q11EdgeS004G023082F02U q11EdgeS004G023082Y = q11EdgeS004G023082F02 := by
  refine q11Edge082_exact q11EdgeS004G023082F02U q11EdgeS004G023082Y q11EdgeS004G023082F02LogArgument q11EdgeS004G023082F02AtanArgument q11EdgeS004G023082F02LogValue q11EdgeS004G023082F02AtanValue q11EdgeS004G023082F02
    q11EdgeS004G023082F02LogArgument_exact q11EdgeS004G023082F02AtanArgument_exact q11EdgeS004G023082F02LogValue_exact q11EdgeS004G023082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F02U = N3.frac (1657063812697692956501) (365191213166096245000) := rfl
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
  have hInt18 : (0 : Int) * 365191213166096245000 ≤ (1657063812697692956501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1657063812697692956501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082F02LogValue.lo = N3.frac (3359805888913) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G023082F02LogValue.hi = N3.frac (3359805888953) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3359805888913 : Int) * (2199023255552 : Int) = (3359805888913 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.lo) = N3.frac (3359805888913) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3359805888953 : Int) * (2199023255552 : Int) = (3359805888953 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.hi) = N3.frac (3359805888953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082F02AtanValue.lo = N3.frac (767067453567) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G023082F02AtanValue.hi = N3.frac (5992714481) (4294967296) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3359805888913 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1160782633361 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.lo) - (1 : Rat)) = N3.frac (1160782633361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1657063812697692956501 : Int) * (1160782633361 : Int) * (803063970475493369990862602240000 : Int) = (1923490896150446899456652404429861 : Int) * 365191213166096245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.lo) - (1 : Rat))) = N3.frac (1923490896150446899456652404429861) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (767067453567 : Int) * (1254787453867958390610722816 : Int) = (1408779961643059656089765625 : Int) * 73038242633219249 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082F02AtanValue.lo) = N3.frac (1408779961643059656089765625) (1254787453867958390610722816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1923490896150446899456652404429861 : Int) * 1254787453867958390610722816 + (1408779961643059656089765625 : Int) * 803063970475493369990862602240000) * (803063970475493369990862602240000 : Int) = (2825110071602005079354102404429861 : Int) * 803063970475493369990862602240000 * 1254787453867958390610722816 := rfl
  have hBridge57 : ((q11EdgeS004G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F02AtanValue.lo)) = N3.frac (2825110071602005079354102404429861) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3359805888953 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1160782633401 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.hi) - (1 : Rat)) = N3.frac (1160782633401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1657063812697692956501 : Int) * (1160782633401 : Int) * (803063970475493369990862602240000 : Int) = (1923490896216729451964560122689901 : Int) * 365191213166096245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.hi) - (1 : Rat))) = N3.frac (1923490896216729451964560122689901) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9803026983343424926646272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (5992714481 : Int) * (9803026983343424926646272 : Int) = (11006093450350751836484375 : Int) * 73038242633219249 * 4294967296 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082F02AtanValue.hi) = N3.frac (11006093450350751836484375) (9803026983343424926646272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9803026983343424926646272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1923490896216729451964560122689901 : Int) * 9803026983343424926646272 + (11006093450350751836484375 : Int) * 803063970475493369990862602240000) * (803063970475493369990862602240000 : Int) = (2825110071669463042409360122689901 : Int) * 803063970475493369990862602240000 * 9803026983343424926646272 := rfl
  have hBridge77 : ((q11EdgeS004G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F02AtanValue.hi)) = N3.frac (2825110071669463042409360122689901) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (803063970475493369990862602240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3867987467591 : Int) * 803063970475493369990862602240000 ≤ (2825110071602005079354102404429861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 415324508782153750146017327579136 rfl
  have hInt80 : (2825110071602005079354102404429861 : Int) * 1099511627776 < ((3867987467591 : Int)+1) * 803063970475493369990862602240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387739461693339619844845274660863 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F02AtanValue.lo))) = N3.frac (3867987467591) 1099511627776 := root129_rdn_cert (3867987467591 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (803063970475493369990862602240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3867987467684 : Int)-1) * 803063970475493369990862602240000 < (2825110071669463042409360122689901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 704253990376447750270836776370175 rfl
  have hInt84 : (2825110071669463042409360122689901 : Int) * 1099511627776 ≤ (3867987467684 : Int) * 803063970475493369990862602240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98809980099045619720025825869824 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F02AtanValue.hi))) = N3.frac (3867987467684) 1099511627776 := root129_rup_cert (3867987467684 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082F02.g.lo = N3.frac (3867987467591) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3867987467591 : Int) * 1099511627776 = (3867987467591 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F02AtanValue.lo))) = q11EdgeS004G023082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082F02.g.hi = N3.frac (966996866921) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3867987467684 : Int) * 274877906944 = (966996866921 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F02AtanValue.hi))) = q11EdgeS004G023082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082F02.l.lo = N3.frac (3359805888913) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3359805888913 : Int) * 2199023255552 = (3359805888913 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.lo) = q11EdgeS004G023082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082F02.l.hi = N3.frac (3359805888953) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3359805888953 : Int) * 2199023255552 = (3359805888953 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F02LogValue.hi) = q11EdgeS004G023082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082F02.a.lo = N3.frac (767067453567) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (767067453567 : Int) * 549755813888 = (767067453567 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G023082F02AtanValue.lo = q11EdgeS004G023082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082F02.a.hi = N3.frac (5992714481) (4294967296) := rfl
  have hInt112 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (5992714481 : Int) * 4294967296 = (5992714481 : Int) * 4294967296 := rfl
  have hBridge115 : q11EdgeS004G023082F02AtanValue.hi = q11EdgeS004G023082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082F02_exact : edge (q11EdgeS004G023082X + frequencyEdge 2) q11EdgeS004G023082Y = q11EdgeS004G023082F02 := by
  rw [q11EdgeS004G023082F02U_exact]
  exact q11EdgeS004G023082F02AtU_exact

end Li2Lean.P0.Q11Data
end
