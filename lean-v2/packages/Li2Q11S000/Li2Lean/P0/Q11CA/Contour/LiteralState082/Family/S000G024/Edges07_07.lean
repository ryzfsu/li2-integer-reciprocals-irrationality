/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G024.Coordinates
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
def q11EdgeS000G024082P07U : Rat := ((800593503762133625387 : Rat) / 625220746736093455625)
def q11EdgeS000G024082P07LogArgument : Rat := ((641673469490346774038097846767532050899769 : Rat) / 390900982149238315444994367913953844140625)
def q11EdgeS000G024082P07AtanArgument : Rat := ((800593503762133625387 : Rat) / 26898163956250000000)
theorem q11EdgeS000G024082P07U_exact : q11EdgeS000G024082X - pinnedEdge 7 = q11EdgeS000G024082P07U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625220746736093455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 32 - (36 : Int) * 5001765973888747645000) * (625220746736093455625 : Int) = (800593503762133625387 : Int) * 5001765973888747645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G024082X - pinnedEdge 7) = N3.frac (800593503762133625387) (625220746736093455625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082P07U = N3.frac (800593503762133625387) (625220746736093455625) := rfl
  have hInt9 : (625220746736093455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625220746736093455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800593503762133625387 : Int) * 625220746736093455625 = (800593503762133625387 : Int) * 625220746736093455625 := rfl
  have hBridge12 : (q11EdgeS000G024082X - pinnedEdge 7) = q11EdgeS000G024082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082P07LogArgument_exact : q11EdgeS000G024082P07U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082P07LogArgument := by
  have hBridge1 : q11EdgeS000G024082P07U = N3.frac (800593503762133625387) (625220746736093455625) := rfl
  have hInt2 : (625220746736093455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625220746736093455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390900982149238315444994367913953844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800593503762133625387 : Int) * (800593503762133625387 : Int) * (390900982149238315444994367913953844140625 : Int) = (640949958266129467386183784267532050899769 : Int) * 625220746736093455625 * 625220746736093455625 := rfl
  have hBridge6 : (q11EdgeS000G024082P07U * q11EdgeS000G024082P07U) = N3.frac (640949958266129467386183784267532050899769) (390900982149238315444994367913953844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07U ^ 2) = (q11EdgeS000G024082P07U * q11EdgeS000G024082P07U) := pow_two q11EdgeS000G024082P07U
  have hBridge8 : (q11EdgeS000G024082P07U ^ 2) = N3.frac (640949958266129467386183784267532050899769) (390900982149238315444994367913953844140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt10 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000706514302050087539185581859721841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43037062330000000 : Int) * (43037062330000000 : Int) * (1000706514302050087539185581859721841 : Int) = (1852188733996305028900000000000000 : Int) * 1000353194777749529 * 1000353194777749529 := rfl
  have hBridge14 : (q11EdgeS000G024082Y * q11EdgeS000G024082Y) = N3.frac (1852188733996305028900000000000000) (1000706514302050087539185581859721841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G024082Y ^ 2) = (q11EdgeS000G024082Y * q11EdgeS000G024082Y) := pow_two q11EdgeS000G024082Y
  have hBridge16 : (q11EdgeS000G024082Y ^ 2) = N3.frac (1852188733996305028900000000000000) (1000706514302050087539185581859721841) := hBridge15.trans hBridge14
  have hInt17 : (390900982149238315444994367913953844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000706514302050087539185581859721841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390900982149238315444994367913953844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((640949958266129467386183784267532050899769 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 390900982149238315444994367913953844140625) * (390900982149238315444994367913953844140625 : Int) = (641673469490346774038097846767532050899769 : Int) * 390900982149238315444994367913953844140625 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082P07U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (641673469490346774038097846767532050899769) (390900982149238315444994367913953844140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082P07LogArgument = N3.frac (641673469490346774038097846767532050899769) (390900982149238315444994367913953844140625) := rfl
  have hInt23 : (390900982149238315444994367913953844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390900982149238315444994367913953844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641673469490346774038097846767532050899769 : Int) * 390900982149238315444994367913953844140625 = (641673469490346774038097846767532050899769 : Int) * 390900982149238315444994367913953844140625 := rfl
  have hBridge26 : ((q11EdgeS000G024082P07U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082P07AtanArgument_exact : q11EdgeS000G024082P07U / q11EdgeS000G024082Y = q11EdgeS000G024082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G024082P07U = N3.frac (800593503762133625387) (625220746736093455625) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (625220746736093455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26898163956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800593503762133625387 : Int) * 1000353194777749529 * (26898163956250000000 : Int) = (800593503762133625387 : Int) * 625220746736093455625 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082P07U / q11EdgeS000G024082Y) = N3.frac (800593503762133625387) (26898163956250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082P07AtanArgument = N3.frac (800593503762133625387) (26898163956250000000) := rfl
  have hInt10 : (26898163956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26898163956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800593503762133625387 : Int) * 26898163956250000000 = (800593503762133625387 : Int) * 26898163956250000000 := rfl
  have hBridge13 : (q11EdgeS000G024082P07U / q11EdgeS000G024082Y) = q11EdgeS000G024082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082P07LogK : Int := 1
def q11EdgeS000G024082P07LogDown : Rat := ((451218769687 : Rat) / 549755813888)
def q11EdgeS000G024082P07LogUp : Rat := ((902437539375 : Rat) / 1099511627776)
def q11EdgeS000G024082P07LogY : Rat := ((-98537044201 : Rat) / 1000974583575)
theorem q11EdgeS000G024082P07LogK_exact : logRed q11EdgeS000G024082P07LogArgument = q11EdgeS000G024082P07LogK := by
  have hBridge1 : q11EdgeS000G024082P07LogArgument = N3.frac (641673469490346774038097846767532050899769) (390900982149238315444994367913953844140625) := rfl
  have hInt2 : (390900982149238315444994367913953844140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-193561448807628540646384676048223936723796 : Int) * 641673469490346774038097846767532050899769 + (317735825919595136561130144769183336211493 : Int) * 390900982149238315444994367913953844140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082P07LogArgument.num = (641673469490346774038097846767532050899769 : Int) ∧ q11EdgeS000G024082P07LogArgument.den = (390900982149238315444994367913953844140625 : Nat) := N3.canonical hInt2 (-193561448807628540646384676048223936723796) (317735825919595136561130144769183336211493) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641673469490346774038097846767532050899769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641673469490346774038097846767532050899769 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641673469490346774038097846767532050899769 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390900982149238315444994367913953844140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390900982149238315444994367913953844140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390900982149238315444994367913953844140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390900982149238315444994367913953844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390900982149238315444994367913953844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641673469490346774038097846767532050899769 : Int) * 1 * (390900982149238315444994367913953844140625 : Int) = (641673469490346774038097846767532050899769 : Int) * 390900982149238315444994367913953844140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082P07LogArgument / pow2z (0 : Int)) = N3.frac (641673469490346774038097846767532050899769) (390900982149238315444994367913953844140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (390900982149238315444994367913953844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390900982149238315444994367913953844140624 rfl
  have hInt41 : (4 : Int) * 390900982149238315444994367913953844140625 < (641673469490346774038097846767532050899769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361416479874087060334316068646780776136806 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G024082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G024082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641673469490346774038097846767532050899769 : Int) - (Nat.log2 390900982149238315444994367913953844140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G024082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G024082P07LogDown_exact : rdn (q11EdgeS000G024082P07LogArgument / pow2z q11EdgeS000G024082P07LogK) = q11EdgeS000G024082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G024082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P07LogArgument = N3.frac (641673469490346774038097846767532050899769) (390900982149238315444994367913953844140625) := rfl
  have hInt10 : (390900982149238315444994367913953844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781801964298476630889988735827907688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641673469490346774038097846767532050899769 : Int) * 1 * (781801964298476630889988735827907688281250 : Int) = (641673469490346774038097846767532050899769 : Int) * 390900982149238315444994367913953844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P07LogArgument / pow2z q11EdgeS000G024082P07LogK) = N3.frac (641673469490346774038097846767532050899769) (781801964298476630889988735827907688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781801964298476630889988735827907688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902437539374 : Int) * 781801964298476630889988735827907688281250 ≤ (641673469490346774038097846767532050899769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 727607764336345687015856219708833351446244 rfl
  have hInt18 : (641673469490346774038097846767532050899769 : Int) * 1099511627776 < ((902437539374 : Int)+1) * 781801964298476630889988735827907688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54194199962130943874132516119074336835005 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082P07LogArgument / pow2z q11EdgeS000G024082P07LogK)) = N3.frac (902437539374) 1099511627776 := root129_rdn_cert (902437539374 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P07LogDown = N3.frac (451218769687) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902437539374 : Int) * 549755813888 = (451218769687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082P07LogArgument / pow2z q11EdgeS000G024082P07LogK)) = q11EdgeS000G024082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P07LogUp_exact : rup (q11EdgeS000G024082P07LogArgument / pow2z q11EdgeS000G024082P07LogK) = q11EdgeS000G024082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G024082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P07LogArgument = N3.frac (641673469490346774038097846767532050899769) (390900982149238315444994367913953844140625) := rfl
  have hInt10 : (390900982149238315444994367913953844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781801964298476630889988735827907688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641673469490346774038097846767532050899769 : Int) * 1 * (781801964298476630889988735827907688281250 : Int) = (641673469490346774038097846767532050899769 : Int) * 390900982149238315444994367913953844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P07LogArgument / pow2z q11EdgeS000G024082P07LogK) = N3.frac (641673469490346774038097846767532050899769) (781801964298476630889988735827907688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781801964298476630889988735827907688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902437539375 : Int)-1) * 781801964298476630889988735827907688281250 < (641673469490346774038097846767532050899769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 727607764336345687015856219708833351446243 rfl
  have hInt18 : (641673469490346774038097846767532050899769 : Int) * 1099511627776 ≤ (902437539375 : Int) * 781801964298476630889988735827907688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54194199962130943874132516119074336835006 rfl
  have hBridge19 : (rup (q11EdgeS000G024082P07LogArgument / pow2z q11EdgeS000G024082P07LogK)) = N3.frac (902437539375) 1099511627776 := root129_rup_cert (902437539375 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P07LogUp = N3.frac (902437539375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902437539375 : Int) * 1099511627776 = (902437539375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082P07LogArgument / pow2z q11EdgeS000G024082P07LogK)) = q11EdgeS000G024082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P07LogY_exact : logCoordinate q11EdgeS000G024082P07LogDown = q11EdgeS000G024082P07LogY := by
  have hBridge1 : q11EdgeS000G024082P07LogDown = N3.frac (451218769687) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((451218769687 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98537044201 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082P07LogDown - (1 : Rat)) = N3.frac (-98537044201) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((451218769687 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000974583575 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082P07LogDown + (1 : Rat)) = N3.frac (1000974583575) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98537044201 : Int) * 549755813888 * (1000974583575 : Int) = (-98537044201 : Int) * 549755813888 * (1000974583575 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082P07LogDown - (1 : Rat)) / (q11EdgeS000G024082P07LogDown + (1 : Rat))) = N3.frac (-98537044201) (1000974583575) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082P07LogDown = ((q11EdgeS000G024082P07LogDown - (1 : Rat)) / (q11EdgeS000G024082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082P07LogDown = N3.frac (-98537044201) (1000974583575) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt23 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98537044201 : Int) * 1000974583575 = (-98537044201 : Int) * 1000974583575 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082P07LogDown = q11EdgeS000G024082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082P07LogH0 : Rat := ((78006360980816342437389393464374664906670099925962542221752117544955289739625860582510710766074376647563561752017568567132 : Rat) / 77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125)
def q11EdgeS000G024082P07LogH1 : Rat := ((26018917626889806142928290052460725261820360540860751027903610569523456908990460311207289165960207 : Rat) / 77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125)
def q11EdgeS000G024082P07LogH2 : Rat := ((15598307783631691363812415490601930836416699697534639393386252032999992032 : Rat) / 77451356072409792557503468676384874892750825453996104035331001604736328125)
def q11EdgeS000G024082P07LogH3 : Rat := ((11126836917042625212099428181264750310396370787607 : Rat) / 77300610839949363336593441954708062796430655078125)
def q11EdgeS000G024082P07LogH4 : Rat := ((1234315247590379967460276 : Rat) / 11021451286594591257586875)
def q11EdgeS000G024082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P07LogP1 : Rat := ((9709549079869827728401 : Rat) / 1001950116963144659780625)
def q11EdgeS000G024082P07LogP2 : Rat := ((94275343334401018280125783662453243822016801 : Rat) / 1003904036882459264111603142268935880473125390625)
def q11EdgeS000G024082P07LogP3 : Rat := ((915371073126945503795243861412509226720287333300654940164286865201 : Rat) / 1005861767174153150097447645147855518087673057844105247212090929931640625)
def q11EdgeS000G024082P07LogP4 : Rat := ((8887840360819190507640297702628170093581250627548300826915874288872806921582907126273601 : Rat) / 1007823315268898130473191050724526005250288494020340875568300988113309874280003885254058837890625)
def q11EdgeS000G024082P07LogP5 : Rat := ((86296922197421888870426475704587586997071616042430999146280959832188367205017256025473509136399800221844242001 : Rat) / 1009788688611856697123441366825723421298103231852400280708551948270666732075057160381454675286860574775051975250244140625)
def q11EdgeS000G024082P07LogP6 : Rat := ((837904201517575813059271052369492006592458721974032301503123905431054892948139436027920916432872617862308513092579659957571544770401 : Rat) / 1011757894662710279601599140765685984103393117747292676474476028821143045328994756536693625019608255147582111876078218320986843168735504150390625)
theorem q11EdgeS000G024082P07LogH6_exact : hsum (q11EdgeS000G024082P07LogY ^ 2) 6 0 = q11EdgeS000G024082P07LogH6 := by
  have hBridge1 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt2 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge6 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge8 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082P07LogH5_exact : hsum (q11EdgeS000G024082P07LogY ^ 2) 5 1 = q11EdgeS000G024082P07LogH5 := by
  have hBridge1 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt2 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge6 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge8 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9709549079869827728401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1001950116963144659780625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH6)) = q11EdgeS000G024082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P07LogY ^ 2) 5 0 q11EdgeS000G024082P07LogH6 q11EdgeS000G024082P07LogH5 q11EdgeS000G024082P07LogH6_exact hBridge32
theorem q11EdgeS000G024082P07LogH4_exact : hsum (q11EdgeS000G024082P07LogY ^ 2) 4 2 = q11EdgeS000G024082P07LogH4 := by
  have hBridge1 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt2 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge6 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge8 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P07LogH4 = N3.frac (1234315247590379967460276) (11021451286594591257586875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11021451286594591257586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9709549079869827728401 : Int) * (1 : Int) * (11021451286594591257586875 : Int) = (9709549079869827728401 : Int) * 1001950116963144659780625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH5) = N3.frac (9709549079869827728401) (11021451286594591257586875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11021451286594591257586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11021451286594591257586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11021451286594591257586875 + (9709549079869827728401 : Int) * 9) * (11021451286594591257586875 : Int) = (1234315247590379967460276 : Int) * 9 * 11021451286594591257586875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH5)) = N3.frac (1234315247590379967460276) (11021451286594591257586875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11021451286594591257586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11021451286594591257586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1234315247590379967460276 : Int) * 11021451286594591257586875 = (1234315247590379967460276 : Int) * 11021451286594591257586875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH5)) = q11EdgeS000G024082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P07LogY ^ 2) 4 1 q11EdgeS000G024082P07LogH5 q11EdgeS000G024082P07LogH4 q11EdgeS000G024082P07LogH5_exact hBridge32
theorem q11EdgeS000G024082P07LogH3_exact : hsum (q11EdgeS000G024082P07LogY ^ 2) 3 3 = q11EdgeS000G024082P07LogH3 := by
  have hBridge1 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt2 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge6 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge8 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P07LogH3 = N3.frac (11126836917042625212099428181264750310396370787607) (77300610839949363336593441954708062796430655078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P07LogH4 = N3.frac (1234315247590379967460276) (11021451286594591257586875) := rfl
  have hInt19 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11021451286594591257586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11042944405707051905227634564958294685204379296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9709549079869827728401 : Int) * (1234315247590379967460276 : Int) * (11042944405707051905227634564958294685204379296875 : Int) = (11984644476510472410256230900922232170284498676 : Int) * 1001950116963144659780625 * 11021451286594591257586875 := rfl
  have hBridge23 : ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH4) = N3.frac (11984644476510472410256230900922232170284498676) (11042944405707051905227634564958294685204379296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11042944405707051905227634564958294685204379296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77300610839949363336593441954708062796430655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11042944405707051905227634564958294685204379296875 + (11984644476510472410256230900922232170284498676 : Int) * 7) * (77300610839949363336593441954708062796430655078125 : Int) = (11126836917042625212099428181264750310396370787607 : Int) * 7 * 11042944405707051905227634564958294685204379296875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH4)) = N3.frac (11126836917042625212099428181264750310396370787607) (77300610839949363336593441954708062796430655078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77300610839949363336593441954708062796430655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77300610839949363336593441954708062796430655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11126836917042625212099428181264750310396370787607 : Int) * 77300610839949363336593441954708062796430655078125 = (11126836917042625212099428181264750310396370787607 : Int) * 77300610839949363336593441954708062796430655078125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH4)) = q11EdgeS000G024082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P07LogY ^ 2) 3 2 q11EdgeS000G024082P07LogH4 q11EdgeS000G024082P07LogH3 q11EdgeS000G024082P07LogH4_exact hBridge32
theorem q11EdgeS000G024082P07LogH2_exact : hsum (q11EdgeS000G024082P07LogY ^ 2) 2 4 = q11EdgeS000G024082P07LogH2 := by
  have hBridge1 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt2 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge6 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge8 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P07LogH2 = N3.frac (15598307783631691363812415490601930836416699697534639393386252032999992032) (77451356072409792557503468676384874892750825453996104035331001604736328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P07LogH3 = N3.frac (11126836917042625212099428181264750310396370787607) (77300610839949363336593441954708062796430655078125) := rfl
  have hInt19 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77300610839949363336593441954708062796430655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77451356072409792557503468676384874892750825453996104035331001604736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9709549079869827728401 : Int) * (11126836917042625212099428181264750310396370787607 : Int) * (77451356072409792557503468676384874892750825453996104035331001604736328125 : Int) = (108036569149732852311721755324955857866534606735418586320051712052726407 : Int) * 1001950116963144659780625 * 77300610839949363336593441954708062796430655078125 := rfl
  have hBridge23 : ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH3) = N3.frac (108036569149732852311721755324955857866534606735418586320051712052726407) (77451356072409792557503468676384874892750825453996104035331001604736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77451356072409792557503468676384874892750825453996104035331001604736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77451356072409792557503468676384874892750825453996104035331001604736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77451356072409792557503468676384874892750825453996104035331001604736328125 + (108036569149732852311721755324955857866534606735418586320051712052726407 : Int) * 5) * (77451356072409792557503468676384874892750825453996104035331001604736328125 : Int) = (15598307783631691363812415490601930836416699697534639393386252032999992032 : Int) * 5 * 77451356072409792557503468676384874892750825453996104035331001604736328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH3)) = N3.frac (15598307783631691363812415490601930836416699697534639393386252032999992032) (77451356072409792557503468676384874892750825453996104035331001604736328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77451356072409792557503468676384874892750825453996104035331001604736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77451356072409792557503468676384874892750825453996104035331001604736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15598307783631691363812415490601930836416699697534639393386252032999992032 : Int) * 77451356072409792557503468676384874892750825453996104035331001604736328125 = (15598307783631691363812415490601930836416699697534639393386252032999992032 : Int) * 77451356072409792557503468676384874892750825453996104035331001604736328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH3)) = q11EdgeS000G024082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P07LogY ^ 2) 2 3 q11EdgeS000G024082P07LogH3 q11EdgeS000G024082P07LogH2 q11EdgeS000G024082P07LogH3_exact hBridge32
theorem q11EdgeS000G024082P07LogH1_exact : hsum (q11EdgeS000G024082P07LogY ^ 2) 1 5 = q11EdgeS000G024082P07LogH1 := by
  have hBridge1 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt2 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge6 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge8 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P07LogH1 = N3.frac (26018917626889806142928290052460725261820360540860751027903610569523456908990460311207289165960207) (77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P07LogH2 = N3.frac (15598307783631691363812415490601930836416699697534639393386252032999992032) (77451356072409792557503468676384874892750825453996104035331001604736328125) := rfl
  have hInt19 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77451356072409792557503468676384874892750825453996104035331001604736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9709549079869827728401 : Int) * (15598307783631691363812415490601930836416699697534639393386252032999992032 : Int) * (77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125 : Int) = (151452534988087460783053083864557793729622527672001888317218541281836802470360589686445660100832 : Int) * 1001950116963144659780625 * 77451356072409792557503468676384874892750825453996104035331001604736328125 := rfl
  have hBridge23 : ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH2) = N3.frac (151452534988087460783053083864557793729622527672001888317218541281836802470360589686445660100832) (77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125 + (151452534988087460783053083864557793729622527672001888317218541281836802470360589686445660100832 : Int) * 3) * (77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125 : Int) = (26018917626889806142928290052460725261820360540860751027903610569523456908990460311207289165960207 : Int) * 3 * 77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH2)) = N3.frac (26018917626889806142928290052460725261820360540860751027903610569523456908990460311207289165960207) (77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26018917626889806142928290052460725261820360540860751027903610569523456908990460311207289165960207 : Int) * 77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125 = (26018917626889806142928290052460725261820360540860751027903610569523456908990460311207289165960207 : Int) * 77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH2)) = q11EdgeS000G024082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P07LogY ^ 2) 1 4 q11EdgeS000G024082P07LogH2 q11EdgeS000G024082P07LogH1 q11EdgeS000G024082P07LogH2_exact hBridge32
theorem q11EdgeS000G024082P07LogH0_exact : hsum (q11EdgeS000G024082P07LogY ^ 2) 0 6 = q11EdgeS000G024082P07LogH0 := by
  have hBridge1 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt2 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge6 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge8 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P07LogH0 = N3.frac (78006360980816342437389393464374664906670099925962542221752117544955289739625860582510710766074376647563561752017568567132) (77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P07LogH1 = N3.frac (26018917626889806142928290052460725261820360540860751027903610569523456908990460311207289165960207) (77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125) := rfl
  have hInt19 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9709549079869827728401 : Int) * (26018917626889806142928290052460725261820360540860751027903610569523456908990460311207289165960207 : Int) * (77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125 : Int) = (252631957703376758884408218793961466716151073327720607193617528113951369846459233138700768986112389884559657748769739007 : Int) * 1001950116963144659780625 * 77602395275705156046435710905788502404272214039566247418759176084724860319560299164562530517578125 := rfl
  have hBridge23 : ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH1) = N3.frac (252631957703376758884408218793961466716151073327720607193617528113951369846459233138700768986112389884559657748769739007) (77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125 + (252631957703376758884408218793961466716151073327720607193617528113951369846459233138700768986112389884559657748769739007 : Int) * 1) * (77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125 : Int) = (78006360980816342437389393464374664906670099925962542221752117544955289739625860582510710766074376647563561752017568567132 : Int) * 1 * 77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH1)) = N3.frac (78006360980816342437389393464374664906670099925962542221752117544955289739625860582510710766074376647563561752017568567132) (77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78006360980816342437389393464374664906670099925962542221752117544955289739625860582510710766074376647563561752017568567132 : Int) * 77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125 = (78006360980816342437389393464374664906670099925962542221752117544955289739625860582510710766074376647563561752017568567132 : Int) * 77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P07LogY ^ 2) * q11EdgeS000G024082P07LogH1)) = q11EdgeS000G024082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P07LogY ^ 2) 0 5 q11EdgeS000G024082P07LogH1 q11EdgeS000G024082P07LogH0 q11EdgeS000G024082P07LogH1_exact hBridge32
theorem q11EdgeS000G024082P07LogP0_exact : (q11EdgeS000G024082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P07LogP0 := by
  have hBridge1 : q11EdgeS000G024082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082P07LogP1_exact : (q11EdgeS000G024082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P07LogP1 := by
  have hBridge1 : q11EdgeS000G024082P07LogP1 = N3.frac (9709549079869827728401) (1001950116963144659780625) := rfl
  have hBridge2 : q11EdgeS000G024082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt4 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge8 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge10 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9709549079869827728401 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1 * 1001950116963144659780625 := rfl
  have hBridge15 : (q11EdgeS000G024082P07LogP0 * (q11EdgeS000G024082P07LogY ^ 2)) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9709549079869827728401 : Int) * 1001950116963144659780625 = (9709549079869827728401 : Int) * 1001950116963144659780625 := rfl
  have hBridge19 : (q11EdgeS000G024082P07LogP0 * (q11EdgeS000G024082P07LogY ^ 2)) = q11EdgeS000G024082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P07LogY ^ 2) 0 q11EdgeS000G024082P07LogP0 q11EdgeS000G024082P07LogP1 q11EdgeS000G024082P07LogP0_exact hBridge19
theorem q11EdgeS000G024082P07LogP2_exact : (q11EdgeS000G024082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P07LogP2 := by
  have hBridge1 : q11EdgeS000G024082P07LogP2 = N3.frac (94275343334401018280125783662453243822016801) (1003904036882459264111603142268935880473125390625) := rfl
  have hBridge2 : q11EdgeS000G024082P07LogP1 = N3.frac (9709549079869827728401) (1001950116963144659780625) := rfl
  have hBridge3 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt4 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge8 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge10 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge9.trans hBridge8
  have hInt11 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003904036882459264111603142268935880473125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9709549079869827728401 : Int) * (9709549079869827728401 : Int) * (1003904036882459264111603142268935880473125390625 : Int) = (94275343334401018280125783662453243822016801 : Int) * 1001950116963144659780625 * 1001950116963144659780625 := rfl
  have hBridge15 : (q11EdgeS000G024082P07LogP1 * (q11EdgeS000G024082P07LogY ^ 2)) = N3.frac (94275343334401018280125783662453243822016801) (1003904036882459264111603142268935880473125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003904036882459264111603142268935880473125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003904036882459264111603142268935880473125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94275343334401018280125783662453243822016801 : Int) * 1003904036882459264111603142268935880473125390625 = (94275343334401018280125783662453243822016801 : Int) * 1003904036882459264111603142268935880473125390625 := rfl
  have hBridge19 : (q11EdgeS000G024082P07LogP1 * (q11EdgeS000G024082P07LogY ^ 2)) = q11EdgeS000G024082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P07LogY ^ 2) 1 q11EdgeS000G024082P07LogP1 q11EdgeS000G024082P07LogP2 q11EdgeS000G024082P07LogP1_exact hBridge19
theorem q11EdgeS000G024082P07LogP3_exact : (q11EdgeS000G024082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P07LogP3 := by
  have hBridge1 : q11EdgeS000G024082P07LogP3 = N3.frac (915371073126945503795243861412509226720287333300654940164286865201) (1005861767174153150097447645147855518087673057844105247212090929931640625) := rfl
  have hBridge2 : q11EdgeS000G024082P07LogP2 = N3.frac (94275343334401018280125783662453243822016801) (1003904036882459264111603142268935880473125390625) := rfl
  have hBridge3 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt4 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge8 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge10 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge9.trans hBridge8
  have hInt11 : (1003904036882459264111603142268935880473125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1005861767174153150097447645147855518087673057844105247212090929931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94275343334401018280125783662453243822016801 : Int) * (9709549079869827728401 : Int) * (1005861767174153150097447645147855518087673057844105247212090929931640625 : Int) = (915371073126945503795243861412509226720287333300654940164286865201 : Int) * 1003904036882459264111603142268935880473125390625 * 1001950116963144659780625 := rfl
  have hBridge15 : (q11EdgeS000G024082P07LogP2 * (q11EdgeS000G024082P07LogY ^ 2)) = N3.frac (915371073126945503795243861412509226720287333300654940164286865201) (1005861767174153150097447645147855518087673057844105247212090929931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1005861767174153150097447645147855518087673057844105247212090929931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1005861767174153150097447645147855518087673057844105247212090929931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (915371073126945503795243861412509226720287333300654940164286865201 : Int) * 1005861767174153150097447645147855518087673057844105247212090929931640625 = (915371073126945503795243861412509226720287333300654940164286865201 : Int) * 1005861767174153150097447645147855518087673057844105247212090929931640625 := rfl
  have hBridge19 : (q11EdgeS000G024082P07LogP2 * (q11EdgeS000G024082P07LogY ^ 2)) = q11EdgeS000G024082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P07LogY ^ 2) 2 q11EdgeS000G024082P07LogP2 q11EdgeS000G024082P07LogP3 q11EdgeS000G024082P07LogP2_exact hBridge19
theorem q11EdgeS000G024082P07LogP4_exact : (q11EdgeS000G024082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P07LogP4 := by
  have hBridge1 : q11EdgeS000G024082P07LogP4 = N3.frac (8887840360819190507640297702628170093581250627548300826915874288872806921582907126273601) (1007823315268898130473191050724526005250288494020340875568300988113309874280003885254058837890625) := rfl
  have hBridge2 : q11EdgeS000G024082P07LogP3 = N3.frac (915371073126945503795243861412509226720287333300654940164286865201) (1005861767174153150097447645147855518087673057844105247212090929931640625) := rfl
  have hBridge3 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt4 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge8 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge10 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge9.trans hBridge8
  have hInt11 : (1005861767174153150097447645147855518087673057844105247212090929931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1007823315268898130473191050724526005250288494020340875568300988113309874280003885254058837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (915371073126945503795243861412509226720287333300654940164286865201 : Int) * (9709549079869827728401 : Int) * (1007823315268898130473191050724526005250288494020340875568300988113309874280003885254058837890625 : Int) = (8887840360819190507640297702628170093581250627548300826915874288872806921582907126273601 : Int) * 1005861767174153150097447645147855518087673057844105247212090929931640625 * 1001950116963144659780625 := rfl
  have hBridge15 : (q11EdgeS000G024082P07LogP3 * (q11EdgeS000G024082P07LogY ^ 2)) = N3.frac (8887840360819190507640297702628170093581250627548300826915874288872806921582907126273601) (1007823315268898130473191050724526005250288494020340875568300988113309874280003885254058837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1007823315268898130473191050724526005250288494020340875568300988113309874280003885254058837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1007823315268898130473191050724526005250288494020340875568300988113309874280003885254058837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8887840360819190507640297702628170093581250627548300826915874288872806921582907126273601 : Int) * 1007823315268898130473191050724526005250288494020340875568300988113309874280003885254058837890625 = (8887840360819190507640297702628170093581250627548300826915874288872806921582907126273601 : Int) * 1007823315268898130473191050724526005250288494020340875568300988113309874280003885254058837890625 := rfl
  have hBridge19 : (q11EdgeS000G024082P07LogP3 * (q11EdgeS000G024082P07LogY ^ 2)) = q11EdgeS000G024082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P07LogY ^ 2) 3 q11EdgeS000G024082P07LogP3 q11EdgeS000G024082P07LogP4 q11EdgeS000G024082P07LogP3_exact hBridge19
theorem q11EdgeS000G024082P07LogP5_exact : (q11EdgeS000G024082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P07LogP5 := by
  have hBridge1 : q11EdgeS000G024082P07LogP5 = N3.frac (86296922197421888870426475704587586997071616042430999146280959832188367205017256025473509136399800221844242001) (1009788688611856697123441366825723421298103231852400280708551948270666732075057160381454675286860574775051975250244140625) := rfl
  have hBridge2 : q11EdgeS000G024082P07LogP4 = N3.frac (8887840360819190507640297702628170093581250627548300826915874288872806921582907126273601) (1007823315268898130473191050724526005250288494020340875568300988113309874280003885254058837890625) := rfl
  have hBridge3 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt4 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge8 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge10 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge9.trans hBridge8
  have hInt11 : (1007823315268898130473191050724526005250288494020340875568300988113309874280003885254058837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1009788688611856697123441366825723421298103231852400280708551948270666732075057160381454675286860574775051975250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8887840360819190507640297702628170093581250627548300826915874288872806921582907126273601 : Int) * (9709549079869827728401 : Int) * (1009788688611856697123441366825723421298103231852400280708551948270666732075057160381454675286860574775051975250244140625 : Int) = (86296922197421888870426475704587586997071616042430999146280959832188367205017256025473509136399800221844242001 : Int) * 1007823315268898130473191050724526005250288494020340875568300988113309874280003885254058837890625 * 1001950116963144659780625 := rfl
  have hBridge15 : (q11EdgeS000G024082P07LogP4 * (q11EdgeS000G024082P07LogY ^ 2)) = N3.frac (86296922197421888870426475704587586997071616042430999146280959832188367205017256025473509136399800221844242001) (1009788688611856697123441366825723421298103231852400280708551948270666732075057160381454675286860574775051975250244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1009788688611856697123441366825723421298103231852400280708551948270666732075057160381454675286860574775051975250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1009788688611856697123441366825723421298103231852400280708551948270666732075057160381454675286860574775051975250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86296922197421888870426475704587586997071616042430999146280959832188367205017256025473509136399800221844242001 : Int) * 1009788688611856697123441366825723421298103231852400280708551948270666732075057160381454675286860574775051975250244140625 = (86296922197421888870426475704587586997071616042430999146280959832188367205017256025473509136399800221844242001 : Int) * 1009788688611856697123441366825723421298103231852400280708551948270666732075057160381454675286860574775051975250244140625 := rfl
  have hBridge19 : (q11EdgeS000G024082P07LogP4 * (q11EdgeS000G024082P07LogY ^ 2)) = q11EdgeS000G024082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P07LogY ^ 2) 4 q11EdgeS000G024082P07LogP4 q11EdgeS000G024082P07LogP5 q11EdgeS000G024082P07LogP4_exact hBridge19
theorem q11EdgeS000G024082P07LogP6_exact : (q11EdgeS000G024082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P07LogP6 := by
  have hBridge1 : q11EdgeS000G024082P07LogP6 = N3.frac (837904201517575813059271052369492006592458721974032301503123905431054892948139436027920916432872617862308513092579659957571544770401) (1011757894662710279601599140765685984103393117747292676474476028821143045328994756536693625019608255147582111876078218320986843168735504150390625) := rfl
  have hBridge2 : q11EdgeS000G024082P07LogP5 = N3.frac (86296922197421888870426475704587586997071616042430999146280959832188367205017256025473509136399800221844242001) (1009788688611856697123441366825723421298103231852400280708551948270666732075057160381454675286860574775051975250244140625) := rfl
  have hBridge3 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hInt4 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge8 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge10 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge9.trans hBridge8
  have hInt11 : (1009788688611856697123441366825723421298103231852400280708551948270666732075057160381454675286860574775051975250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1011757894662710279601599140765685984103393117747292676474476028821143045328994756536693625019608255147582111876078218320986843168735504150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86296922197421888870426475704587586997071616042430999146280959832188367205017256025473509136399800221844242001 : Int) * (9709549079869827728401 : Int) * (1011757894662710279601599140765685984103393117747292676474476028821143045328994756536693625019608255147582111876078218320986843168735504150390625 : Int) = (837904201517575813059271052369492006592458721974032301503123905431054892948139436027920916432872617862308513092579659957571544770401 : Int) * 1009788688611856697123441366825723421298103231852400280708551948270666732075057160381454675286860574775051975250244140625 * 1001950116963144659780625 := rfl
  have hBridge15 : (q11EdgeS000G024082P07LogP5 * (q11EdgeS000G024082P07LogY ^ 2)) = N3.frac (837904201517575813059271052369492006592458721974032301503123905431054892948139436027920916432872617862308513092579659957571544770401) (1011757894662710279601599140765685984103393117747292676474476028821143045328994756536693625019608255147582111876078218320986843168735504150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1011757894662710279601599140765685984103393117747292676474476028821143045328994756536693625019608255147582111876078218320986843168735504150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1011757894662710279601599140765685984103393117747292676474476028821143045328994756536693625019608255147582111876078218320986843168735504150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (837904201517575813059271052369492006592458721974032301503123905431054892948139436027920916432872617862308513092579659957571544770401 : Int) * 1011757894662710279601599140765685984103393117747292676474476028821143045328994756536693625019608255147582111876078218320986843168735504150390625 = (837904201517575813059271052369492006592458721974032301503123905431054892948139436027920916432872617862308513092579659957571544770401 : Int) * 1011757894662710279601599140765685984103393117747292676474476028821143045328994756536693625019608255147582111876078218320986843168735504150390625 := rfl
  have hBridge19 : (q11EdgeS000G024082P07LogP5 * (q11EdgeS000G024082P07LogY ^ 2)) = q11EdgeS000G024082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P07LogY ^ 2) 5 q11EdgeS000G024082P07LogP5 q11EdgeS000G024082P07LogP6 q11EdgeS000G024082P07LogP5_exact hBridge19
def q11EdgeS000G024082P07LogPositive : QI := ⟨((136236438075 : Rat) / 274877906944), ((272472876151 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082P07LogPositive_exact : logPos q11EdgeS000G024082P07LogArgument q11EdgeS000G024082P07LogK = q11EdgeS000G024082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082P07LogArgument q11EdgeS000G024082P07LogK q11EdgeS000G024082P07LogDown q11EdgeS000G024082P07LogUp q11EdgeS000G024082P07LogY q11EdgeS000G024082P07LogH0 q11EdgeS000G024082P07LogP6 q11EdgeS000G024082P07LogPositive
    q11EdgeS000G024082P07LogDown_exact q11EdgeS000G024082P07LogUp_exact q11EdgeS000G024082P07LogY_exact q11EdgeS000G024082P07LogH0_exact q11EdgeS000G024082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P07LogDown = N3.frac (451218769687) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G024082P07LogUp = N3.frac (902437539375) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G024082P07LogY = N3.frac (-98537044201) (1000974583575) := rfl
  have hBridge7 : q11EdgeS000G024082P07LogH0 = N3.frac (78006360980816342437389393464374664906670099925962542221752117544955289739625860582510710766074376647563561752017568567132) (77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125) := rfl
  have hBridge8 : q11EdgeS000G024082P07LogP6 = N3.frac (837904201517575813059271052369492006592458721974032301503123905431054892948139436027920916432872617862308513092579659957571544770401) (1011757894662710279601599140765685984103393117747292676474476028821143045328994756536693625019608255147582111876078218320986843168735504150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (451218769687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451218769686 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000974583575 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000974583574 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98537044201 : Int) * 1 < (0 : Int) * 1000974583575 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98537044200 rfl
  have hBridge16 : q11EdgeS000G024082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G024082P07LogY) = N3.frac (98537044201) (1000974583575) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98537044201) (1000974583575))
  have hInt18 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98537044201 : Int) * (78006360980816342437389393464374664906670099925962542221752117544955289739625860582510710766074376647563561752017568567132 : Int) * (77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875 : Int) = (-7686516239925861647816190738847666874733115176129657850375117150192606989642275205421521514312597422974492883315548154828034119801532 : Int) * 1000974583575 * 77753729023112965678504985245580703439953948852634821614558500016841338369779401349372009997088264257679002094268798828125 := rfl
  have hBridge22 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogH0) = N3.frac (-7686516239925861647816190738847666874733115176129657850375117150192606989642275205421521514312597422974492883315548154828034119801532) (77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7686516239925861647816190738847666874733115176129657850375117150192606989642275205421521514312597422974492883315548154828034119801532 : Int) * (77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875 : Int) = (-15373032479851723295632381477695333749466230352259315700750234300385213979284550410843043028625194845948985766631096309656068239603064 : Int) * 1 * 77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogH0)) = N3.frac (-15373032479851723295632381477695333749466230352259315700750234300385213979284550410843043028625194845948985766631096309656068239603064) (77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1011757894662710279601599140765685984103393117747292676474476028821143045328994756536693625019608255147582111876078218320986843168735504150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1012743937288725137205082516832010334587107995781617228917685842065563357953697875297675410511359574405983354603276456587977741023878854726254940032958984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98537044201 : Int) * (837904201517575813059271052369492006592458721974032301503123905431054892948139436027920916432872617862308513092579659957571544770401 : Int) * (1012743937288725137205082516832010334587107995781617228917685842065563357953697875297675410511359574405983354603276456587977741023878854726254940032958984375 : Int) = (82564603341140979169789904720172419637517288480423190867415079009039599944488138808594455212678396395700876086502109158352777091660853733494601 : Int) * 1000974583575 * 1011757894662710279601599140765685984103393117747292676474476028821143045328994756536693625019608255147582111876078218320986843168735504150390625 := rfl
  have hBridge32 : ((-q11EdgeS000G024082P07LogY) * q11EdgeS000G024082P07LogP6) = N3.frac (82564603341140979169789904720172419637517288480423190867415079009039599944488138808594455212678396395700876086502109158352777091660853733494601) (1012743937288725137205082516832010334587107995781617228917685842065563357953697875297675410511359574405983354603276456587977741023878854726254940032958984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000974583575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98537044201 : Int) * (-98537044201 : Int) * (1001950116963144659780625 : Int) = (9709549079869827728401 : Int) * 1000974583575 * 1000974583575 := rfl
  have hBridge37 : (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) = N3.frac (9709549079869827728401) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G024082P07LogY ^ 2) = (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogY) := pow_two q11EdgeS000G024082P07LogY
  have hBridge39 : (q11EdgeS000G024082P07LogY ^ 2) = N3.frac (9709549079869827728401) (1001950116963144659780625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1001950116963144659780625 - (9709549079869827728401 : Int) * 1) * (1001950116963144659780625 : Int) = (992240567883274832052224 : Int) * 1 * 1001950116963144659780625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G024082P07LogY ^ 2)) = N3.frac (992240567883274832052224) (1001950116963144659780625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1012743937288725137205082516832010334587107995781617228917685842065563357953697875297675410511359574405983354603276456587977741023878854726254940032958984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1001950116963144659780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1002929789061216929385445438742041302528357583006373149170490830076776154237702045247045763884077117083212658546043973835413570762833920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (992240567883274832052224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (82564603341140979169789904720172419637517288480423190867415079009039599944488138808594455212678396395700876086502109158352777091660853733494601 : Int) * 1001950116963144659780625 * (1002929789061216929385445438742041302528357583006373149170490830076776154237702045247045763884077117083212658546043973835413570762833920000000000000000000000 : Int) = (82564603341140979169789904720172419637517288480423190867415079009039599944488138808594455212678396395700876086502109158352777091660853733494601 : Int) * 1012743937288725137205082516832010334587107995781617228917685842065563357953697875297675410511359574405983354603276456587977741023878854726254940032958984375 * (992240567883274832052224 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G024082P07LogY) * q11EdgeS000G024082P07LogP6) / ((1 : Rat) - (q11EdgeS000G024082P07LogY ^ 2))) = N3.frac (82564603341140979169789904720172419637517288480423190867415079009039599944488138808594455212678396395700876086502109158352777091660853733494601) (1002929789061216929385445438742041302528357583006373149170490830076776154237702045247045763884077117083212658546043973835413570762833920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1002929789061216929385445438742041302528357583006373149170490830076776154237702045247045763884077117083212658546043973835413570762833920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (501464894530608464692722719371020651264178791503186574585245415038388077118851022623522881942038558541606329273021986917706785381416960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (82564603341140979169789904720172419637517288480423190867415079009039599944488138808594455212678396395700876086502109158352777091660853733494601 : Int) * (501464894530608464692722719371020651264178791503186574585245415038388077118851022623522881942038558541606329273021986917706785381416960000000000000000000000 : Int) = (82564603341140979169789904720172419637517288480423190867415079009039599944488138808594455212678396395700876086502109158352777091660853733494601 : Int) * 1 * 1002929789061216929385445438742041302528357583006373149170490830076776154237702045247045763884077117083212658546043973835413570762833920000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G024082P07LogY) * q11EdgeS000G024082P07LogP6) / ((1 : Rat) - (q11EdgeS000G024082P07LogY ^ 2)))) = N3.frac (82564603341140979169789904720172419637517288480423190867415079009039599944488138808594455212678396395700876086502109158352777091660853733494601) (501464894530608464692722719371020651264178791503186574585245415038388077118851022623522881942038558541606329273021986917706785381416960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G024082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G024082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G024082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G024082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902437539375 : Int) * 549755813888 - (451218769687 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G024082P07LogUp - q11EdgeS000G024082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902437539374 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (451218769687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (902437539374 : Int) = (1 : Int) * 1099511627776 * (451218769687 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G024082P07LogUp - q11EdgeS000G024082P07LogDown) / q11EdgeS000G024082P07LogDown) = N3.frac (1) (902437539374) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (501464894530608464692722719371020651264178791503186574585245415038388077118851022623522881942038558541606329273021986917706785381416960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1103222767967338622323989982616245432781193341307010464087539913084453769661472249771750340272484828791533924400648371218954927839117312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15373032479851723295632381477695333749466230352259315700750234300385213979284550410843043028625194845948985766631096309656068239603064 : Int) * 501464894530608464692722719371020651264178791503186574585245415038388077118851022623522881942038558541606329273021986917706785381416960000000000000000000000 - (82564603341140979169789904720172419637517288480423190867415079009039599944488138808594455212678396395700876086502109158352777091660853733494601 : Int) * 77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875) * (1103222767967338622323989982616245432781193341307010464087539913084453769661472249771750340272484828791533924400648371218954927839117312000000000000000000000 : Int) = (-217910663970125966135347629412411684843055400853392094545252461270316727688262690018948075647029432580945843012166929660976838306123549025154491150074808327 : Int) * 77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875 * 501464894530608464692722719371020651264178791503186574585245415038388077118851022623522881942038558541606329273021986917706785381416960000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P07LogY) * q11EdgeS000G024082P07LogP6) / ((1 : Rat) - (q11EdgeS000G024082P07LogY ^ 2))))) = N3.frac (-217910663970125966135347629412411684843055400853392094545252461270316727688262690018948075647029432580945843012166929660976838306123549025154491150074808327) (1103222767967338622323989982616245432781193341307010464087539913084453769661472249771750340272484828791533924400648371218954927839117312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G024082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1103222767967338622323989982616245432781193341307010464087539913084453769661472249771750340272484828791533924400648371218954927839117312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1103222767967338622323989982616245432781193341307010464087539913084453769661472249771750340272484828791533924400648371218954927839117312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-217910663970125966135347629412411684843055400853392094545252461270316727688262690018948075647029432580945843012166929660976838306123549025154491150074808327 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1103222767967338622323989982616245432781193341307010464087539913084453769661472249771750340272484828791533924400648371218954927839117312000000000000000000000) * (1103222767967338622323989982616245432781193341307010464087539913084453769661472249771750340272484828791533924400648371218954927839117312000000000000000000000 : Int) = (546785087175973546198961694413508933515170320737818103224171164126371807799368107464121442619085709998240258109589412509608270970278904001077119313926518777 : Int) * 1103222767967338622323989982616245432781193341307010464087539913084453769661472249771750340272484828791533924400648371218954927839117312000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P07LogY) * q11EdgeS000G024082P07LogP6) / ((1 : Rat) - (q11EdgeS000G024082P07LogY ^ 2))))) + ((q11EdgeS000G024082P07LogK : Rat) * L2.lo)) = N3.frac (546785087175973546198961694413508933515170320737818103224171164126371807799368107464121442619085709998240258109589412509608270970278904001077119313926518777) (1103222767967338622323989982616245432781193341307010464087539913084453769661472249771750340272484828791533924400648371218954927839117312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (501464894530608464692722719371020651264178791503186574585245415038388077118851022623522881942038558541606329273021986917706785381416960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15373032479851723295632381477695333749466230352259315700750234300385213979284550410843043028625194845948985766631096309656068239603064 : Int) * 501464894530608464692722719371020651264178791503186574585245415038388077118851022623522881942038558541606329273021986917706785381416960000000000000000000000 + (82564603341140979169789904720172419637517288480423190867415079009039599944488138808594455212678396395700876086502109158352777091660853733494601 : Int) * 77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875) * (1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000 : Int) = (-363184439949604469801077681840107682103811070344978364126564332050833502234371526298653879727119361630016763446709743010327048376377994676585305656079053471 : Int) * 77829506530313892370224794934756663734863473969942989607177103711834389161535605630300440794596162277849795617332263801097869873046875 * 501464894530608464692722719371020651264178791503186574585245415038388077118851022623522881942038558541606329273021986917706785381416960000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P07LogY) * q11EdgeS000G024082P07LogP6) / ((1 : Rat) - (q11EdgeS000G024082P07LogY ^ 2))))) = N3.frac (-363184439949604469801077681840107682103811070344978364126564332050833502234371526298653879727119361630016763446709743010327048376377994676585305656079053471) (1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902437539374 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-363184439949604469801077681840107682103811070344978364126564332050833502234371526298653879727119361630016763446709743010327048376377994676585305656079053471 : Int) * 902437539374 + (1 : Int) * 1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000) * (1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000 : Int) = (-363184439947566982957883675895150245648721782272083535413568660112716665374502092944798292452015703817493031512169712611078431515173514676585305656079053471 : Int) * 1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000 * 902437539374 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P07LogY) * q11EdgeS000G024082P07LogP6) / ((1 : Rat) - (q11EdgeS000G024082P07LogY ^ 2))))) + ((q11EdgeS000G024082P07LogUp - q11EdgeS000G024082P07LogDown) / q11EdgeS000G024082P07LogDown)) = N3.frac (-363184439947566982957883675895150245648721782272083535413568660112716665374502092944798292452015703817493031512169712611078431515173514676585305656079053471) (1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G024082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-363184439947566982957883675895150245648721782272083535413568660112716665374502092944798292452015703817493031512169712611078431515173514676585305656079053471 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000) * (1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000 : Int) = (911308478629265537601137235094663015985527737017627203256772704450609244545028469382124994274278654230770054257878332387882640486164987652498969996988353889 : Int) * 1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P07LogY) * q11EdgeS000G024082P07LogP6) / ((1 : Rat) - (q11EdgeS000G024082P07LogY ^ 2))))) + ((q11EdgeS000G024082P07LogUp - q11EdgeS000G024082P07LogDown) / q11EdgeS000G024082P07LogDown)) + ((q11EdgeS000G024082P07LogK : Rat) * L2.hi)) = N3.frac (911308478629265537601137235094663015985527737017627203256772704450609244545028469382124994274278654230770054257878332387882640486164987652498969996988353889) (1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1103222767967338622323989982616245432781193341307010464087539913084453769661472249771750340272484828791533924400648371218954927839117312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544945752300 : Int) * 1103222767967338622323989982616245432781193341307010464087539913084453769661472249771750340272484828791533924400648371218954927839117312000000000000000000000 ≤ (546785087175973546198961694413508933515170320737818103224171164126371807799368107464121442619085709998240258109589412509608270970278904001077119313926518777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47049367543214771194503564796194274022909382452659504943650419737128784656670424286077708886669986126386281771866083564247699143725114164315006552298749952 rfl
  have hInt115 : (546785087175973546198961694413508933515170320737818103224171164126371807799368107464121442619085709998240258109589412509608270970278904001077119313926518777 : Int) * 1099511627776 < ((544945752300 : Int)+1) * 1103222767967338622323989982616245432781193341307010464087539913084453769661472249771750340272484828791533924400648371218954927839117312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1056173400424123851129486417820051158758283958854350959143889493347324985004801825485672631385814842665147642628782287654707228695392197835684993447701250047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P07LogY) * q11EdgeS000G024082P07LogP6) / ((1 : Rat) - (q11EdgeS000G024082P07LogY ^ 2))))) + ((q11EdgeS000G024082P07LogK : Rat) * L2.lo))) = N3.frac (544945752300) 1099511627776 := root129_rdn_cert (544945752300 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544945752302 : Int)-1) * 1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000 < (911308478629265537601137235094663015985527737017627203256772704450609244545028469382124994274278654230770054257878332387882640486164987652498969996988353889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145676913900078859700626904761890814847811262219929006648775504907292153432921550170165660798586282578666272488373821831345775443192015552050802209130020863 rfl
  have hInt119 : (911308478629265537601137235094663015985527737017627203256772704450609244545028469382124994274278654230770054257878332387882640486164987652498969996988353889 : Int) * 1099511627776 ≤ (544945752302 : Int) * 1838704613278897703873316637693742387968655568845017440145899855140756282769120416286250567120808047985889874001080618698258213065195520000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 693027699378818844172689732931851573120844306625088433497124350233464129336198866116084906322221765407223601512706796866912437622003504447949197790869979136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P07LogY) * q11EdgeS000G024082P07LogP6) / ((1 : Rat) - (q11EdgeS000G024082P07LogY ^ 2))))) + ((q11EdgeS000G024082P07LogUp - q11EdgeS000G024082P07LogDown) / q11EdgeS000G024082P07LogDown)) + ((q11EdgeS000G024082P07LogK : Rat) * L2.hi))) = N3.frac (544945752302) 1099511627776 := root129_rup_cert (544945752302 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G024082P07LogPositive.lo = N3.frac (136236438075) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G024082P07LogPositive.hi = N3.frac (272472876151) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544945752300 : Int) * 274877906944 = (136236438075 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P07LogY) * q11EdgeS000G024082P07LogP6) / ((1 : Rat) - (q11EdgeS000G024082P07LogY ^ 2))))) + ((q11EdgeS000G024082P07LogK : Rat) * L2.lo))) = q11EdgeS000G024082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544945752302 : Int) * 549755813888 = (272472876151 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G024082P07LogY * q11EdgeS000G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P07LogY) * q11EdgeS000G024082P07LogP6) / ((1 : Rat) - (q11EdgeS000G024082P07LogY ^ 2))))) + ((q11EdgeS000G024082P07LogUp - q11EdgeS000G024082P07LogDown) / q11EdgeS000G024082P07LogDown)) + ((q11EdgeS000G024082P07LogK : Rat) * L2.hi))) = q11EdgeS000G024082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G024082P07LogValue : QI := ⟨((136236438075 : Rat) / 274877906944), ((272472876151 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082P07LogValue_exact : logI q11EdgeS000G024082P07LogArgument = q11EdgeS000G024082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082P07LogArgument q11EdgeS000G024082P07LogK q11EdgeS000G024082P07LogPositive q11EdgeS000G024082P07LogValue q11EdgeS000G024082P07LogK_exact q11EdgeS000G024082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P07LogArgument = N3.frac (641673469490346774038097846767532050899769) (390900982149238315444994367913953844140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390900982149238315444994367913953844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390900982149238315444994367913953844140624 rfl
  have hInt7 : (0 : Int) * 390900982149238315444994367913953844140625 < (641673469490346774038097846767532050899769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641673469490346774038097846767532050899768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P07LogPositive.lo = N3.frac (136236438075) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G024082P07LogPositive.hi = N3.frac (272472876151) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G024082P07LogValue.lo = N3.frac (136236438075) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G024082P07LogValue.hi = N3.frac (272472876151) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (136236438075 : Int) * 274877906944 = (136236438075 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G024082P07LogPositive.lo = q11EdgeS000G024082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272472876151 : Int) * 549755813888 = (272472876151 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G024082P07LogPositive.hi = q11EdgeS000G024082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082P07AtanMagnitude : Rat := ((800593503762133625387 : Rat) / 26898163956250000000)
def q11EdgeS000G024082P07AtanReduced : Rat := ((26898163956250000000 : Rat) / 800593503762133625387)
def q11EdgeS000G024082P07AtanRatio : Rat := ((26898163956250000000 : Rat) / 800593503762133625387)
def q11EdgeS000G024082P07AtanDown : Rat := ((36941149155 : Rat) / 1099511627776)
def q11EdgeS000G024082P07AtanUp : Rat := ((9235287289 : Rat) / 274877906944)
def q11EdgeS000G024082P07AtanIndex : Nat := 0
theorem q11EdgeS000G024082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082P07AtanArgument = q11EdgeS000G024082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082P07AtanArgument = N3.frac (800593503762133625387) (26898163956250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26898163956250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26898163956249999999 rfl
  have hInt5 : (0 : Int) * 26898163956250000000 ≤ (800593503762133625387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800593503762133625387 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082P07AtanMagnitude = N3.frac (800593503762133625387) (26898163956250000000) := rfl
  have hInt8 : (26898163956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26898163956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800593503762133625387 : Int) * 26898163956250000000 = (800593503762133625387 : Int) * 26898163956250000000 := rfl
  have hBridge11 : q11EdgeS000G024082P07AtanArgument = q11EdgeS000G024082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082P07AtanMagnitude = q11EdgeS000G024082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G024082P07AtanMagnitude = N3.frac (800593503762133625387) (26898163956250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26898163956250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26898163956249999999 rfl
  have hInt5 : (1 : Int) * 26898163956250000000 < (800593503762133625387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773695339805883625386 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26898163956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800593503762133625387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800593503762133625387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26898163956250000000 * (800593503762133625387 : Int) = (26898163956250000000 : Int) * 1 * (800593503762133625387 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082P07AtanMagnitude) = N3.frac (26898163956250000000) (800593503762133625387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082P07AtanReduced = N3.frac (26898163956250000000) (800593503762133625387) := rfl
  have hInt14 : (800593503762133625387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800593503762133625387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26898163956250000000 : Int) * 800593503762133625387 = (26898163956250000000 : Int) * 800593503762133625387 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082P07AtanMagnitude) = q11EdgeS000G024082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082P07AtanIndex_exact : atIdx q11EdgeS000G024082P07AtanReduced = q11EdgeS000G024082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G024082P07AtanReduced = N3.frac (26898163956250000000) (800593503762133625387) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800593503762133625387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800593503762133625386 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (26898163956250000000 : Int) * 8 < (1 : Int) * 800593503762133625387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585408192112133625386 rfl
  have hBridge13 : q11EdgeS000G024082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082P07AtanIndex]
theorem q11EdgeS000G024082P07AtanRatio_exact : (q11EdgeS000G024082P07AtanReduced - (q11EdgeS000G024082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082P07AtanReduced * ((q11EdgeS000G024082P07AtanIndex : Rat) / 4)) = q11EdgeS000G024082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G024082P07AtanReduced = N3.frac (26898163956250000000) (800593503762133625387) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800593503762133625387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800593503762133625387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26898163956250000000 : Int) * 1 - (0 : Int) * 800593503762133625387) * (800593503762133625387 : Int) = (26898163956250000000 : Int) * 800593503762133625387 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082P07AtanReduced - ((q11EdgeS000G024082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (26898163956250000000) (800593503762133625387) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800593503762133625387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26898163956250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800593503762133625387 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082P07AtanReduced * ((q11EdgeS000G024082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082P07AtanReduced * ((q11EdgeS000G024082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800593503762133625387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800593503762133625387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (26898163956250000000 : Int) * 1 * (800593503762133625387 : Int) = (26898163956250000000 : Int) * 800593503762133625387 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P07AtanReduced - ((q11EdgeS000G024082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P07AtanReduced * ((q11EdgeS000G024082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26898163956250000000) (800593503762133625387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082P07AtanRatio = N3.frac (26898163956250000000) (800593503762133625387) := rfl
  have hInt35 : (800593503762133625387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800593503762133625387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (26898163956250000000 : Int) * 800593503762133625387 = (26898163956250000000 : Int) * 800593503762133625387 := rfl
  have hBridge38 : ((q11EdgeS000G024082P07AtanReduced - ((q11EdgeS000G024082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P07AtanReduced * ((q11EdgeS000G024082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082P07AtanDown_exact : rdn q11EdgeS000G024082P07AtanRatio = q11EdgeS000G024082P07AtanDown := by
  have hBridge1 : q11EdgeS000G024082P07AtanRatio = N3.frac (26898163956250000000) (800593503762133625387) := rfl
  have hInt2 : 0 < (800593503762133625387 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36941149155 : Int) * 800593503762133625387 ≤ (26898163956250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721137652337938402015 rfl
  have hInt4 : (26898163956250000000 : Int) * 1099511627776 < ((36941149155 : Int)+1) * 800593503762133625387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79455851424195223371 rfl
  have hBridge5 : (rdn q11EdgeS000G024082P07AtanRatio) = N3.frac (36941149155) 1099511627776 := root129_rdn_cert (36941149155 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36941149155 : Int) * 1099511627776 = (36941149155 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082P07AtanRatio) = q11EdgeS000G024082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082P07AtanUp_exact : rup q11EdgeS000G024082P07AtanRatio = q11EdgeS000G024082P07AtanUp := by
  have hBridge1 : q11EdgeS000G024082P07AtanRatio = N3.frac (26898163956250000000) (800593503762133625387) := rfl
  have hInt2 : 0 < (800593503762133625387 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36941149156 : Int)-1) * 800593503762133625387 < (26898163956250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 721137652337938402014 rfl
  have hInt4 : (26898163956250000000 : Int) * 1099511627776 ≤ (36941149156 : Int) * 800593503762133625387 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79455851424195223372 rfl
  have hBridge5 : (rup q11EdgeS000G024082P07AtanRatio) = N3.frac (36941149156) 1099511627776 := root129_rup_cert (36941149156 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P07AtanUp = N3.frac (9235287289) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36941149156 : Int) * 274877906944 = (9235287289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082P07AtanRatio) = q11EdgeS000G024082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082P07AtanH0 : Rat := ((198758476207749748910430332457675614169667805281676834572081357087136646882635710727875292233727923193951557145703062658977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G024082P07AtanH1 : Rat := ((164359697519204147682799141439371588762013432588116461900127831306729872036255360942760587058201397 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G024082P07AtanH2 : Rat := ((135937626225334868033852742086361762343612990515900208161486074129546713877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G024082P07AtanH3 : Rat := ((16062416443368442929367400196249744081314528041911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G024082P07AtanH4 : Rat := ((13285902179252893306841711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G024082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P07AtanP1 : Rat := ((1364648500891957214025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G024082P07AtanP2 : Rat := ((1862265530986666149162378096651239656700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G024082P07AtanP3 : Rat := ((2541337865123718655248869573857619075089744761565786898476265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G024082P07AtanP4 : Rat := ((3468032907901049619379380294344140232521238436490354756699845349479547904460875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G024082P07AtanP5 : Rat := ((4732645908811142482190081878481208148973943036882467420652992633969141589570806943082769595534558603515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G024082P07AtanP6 : Rat := ((6458398144711580031396972798638151591501804923242029235389708880350509172569379448721823860815076009863673355412391445556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G024082P07AtanH6_exact : hsum (-q11EdgeS000G024082P07AtanDown ^ 2) 6 0 = q11EdgeS000G024082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36941149155 : Int) * (36941149155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07AtanDown ^ 2) = (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) := pow_two q11EdgeS000G024082P07AtanDown
  have hBridge8 : (q11EdgeS000G024082P07AtanDown ^ 2) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P07AtanDown ^ 2)) = N3.frac (-1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082P07AtanH5_exact : hsum (-q11EdgeS000G024082P07AtanDown ^ 2) 5 1 = q11EdgeS000G024082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36941149155 : Int) * (36941149155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07AtanDown ^ 2) = (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) := pow_two q11EdgeS000G024082P07AtanDown
  have hBridge8 : (q11EdgeS000G024082P07AtanDown ^ 2) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P07AtanDown ^ 2)) = N3.frac (-1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1364648500891957214025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH6)) = q11EdgeS000G024082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P07AtanDown ^ 2) 5 0 q11EdgeS000G024082P07AtanH6 q11EdgeS000G024082P07AtanH5 q11EdgeS000G024082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_69e088e05cbb356d : q11EdgeS000G024082P07AtanH4 = N3.frac (13285902179252893306841711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanH4_exact : hsum (-q11EdgeS000G024082P07AtanDown ^ 2) 4 2 = q11EdgeS000G024082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36941149155 : Int) * (36941149155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07AtanDown ^ 2) = (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) := pow_two q11EdgeS000G024082P07AtanDown
  have hBridge8 : (q11EdgeS000G024082P07AtanDown ^ 2) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P07AtanDown ^ 2)) = N3.frac (-1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P07AtanH4 = N3.frac (13285902179252893306841711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69e088e05cbb356d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1364648500891957214025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1364648500891957214025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH5) = N3.frac (-1364648500891957214025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1364648500891957214025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285902179252893306841711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH5)) = N3.frac (13285902179252893306841711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285902179252893306841711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285902179252893306841711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH5)) = q11EdgeS000G024082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P07AtanDown ^ 2) 4 1 q11EdgeS000G024082P07AtanH5 q11EdgeS000G024082P07AtanH4 q11EdgeS000G024082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_52dd4c2daf9a58e8 : q11EdgeS000G024082P07AtanH3 = N3.frac (16062416443368442929367400196249744081314528041911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanH3_exact : hsum (-q11EdgeS000G024082P07AtanDown ^ 2) 3 3 = q11EdgeS000G024082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36941149155 : Int) * (36941149155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07AtanDown ^ 2) = (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) := pow_two q11EdgeS000G024082P07AtanDown
  have hBridge8 : (q11EdgeS000G024082P07AtanDown ^ 2) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P07AtanDown ^ 2)) = N3.frac (-1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P07AtanH3 = N3.frac (16062416443368442929367400196249744081314528041911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_52dd4c2daf9a58e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P07AtanH4 = N3.frac (13285902179252893306841711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69e088e05cbb356d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1364648500891957214025 : Int) * (13285902179252893306841711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2014509610212738696161851947052733557247132975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH4) = N3.frac (-2014509610212738696161851947052733557247132975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2014509610212738696161851947052733557247132975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16062416443368442929367400196249744081314528041911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH4)) = N3.frac (16062416443368442929367400196249744081314528041911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16062416443368442929367400196249744081314528041911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16062416443368442929367400196249744081314528041911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH4)) = q11EdgeS000G024082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P07AtanDown ^ 2) 3 2 q11EdgeS000G024082P07AtanH4 q11EdgeS000G024082P07AtanH3 q11EdgeS000G024082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_13db50595924f743 : q11EdgeS000G024082P07AtanH2 = N3.frac (135937626225334868033852742086361762343612990515900208161486074129546713877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanH2_exact : hsum (-q11EdgeS000G024082P07AtanDown ^ 2) 2 4 = q11EdgeS000G024082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36941149155 : Int) * (36941149155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07AtanDown ^ 2) = (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) := pow_two q11EdgeS000G024082P07AtanDown
  have hBridge8 : (q11EdgeS000G024082P07AtanDown ^ 2) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P07AtanDown ^ 2)) = N3.frac (-1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P07AtanH2 = N3.frac (135937626225334868033852742086361762343612990515900208161486074129546713877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13db50595924f743
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P07AtanH3 = N3.frac (16062416443368442929367400196249744081314528041911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_52dd4c2daf9a58e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1364648500891957214025 : Int) * (16062416443368442929367400196249744081314528041911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-21919552520145068812233094168592675020653908704490322775520673997001775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH3) = N3.frac (-21919552520145068812233094168592675020653908704490322775520673997001775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-21919552520145068812233094168592675020653908704490322775520673997001775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135937626225334868033852742086361762343612990515900208161486074129546713877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH3)) = N3.frac (135937626225334868033852742086361762343612990515900208161486074129546713877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135937626225334868033852742086361762343612990515900208161486074129546713877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135937626225334868033852742086361762343612990515900208161486074129546713877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH3)) = q11EdgeS000G024082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P07AtanDown ^ 2) 2 3 q11EdgeS000G024082P07AtanH3 q11EdgeS000G024082P07AtanH2 q11EdgeS000G024082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5fb742168491e203 : q11EdgeS000G024082P07AtanH1 = N3.frac (164359697519204147682799141439371588762013432588116461900127831306729872036255360942760587058201397) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanH1_exact : hsum (-q11EdgeS000G024082P07AtanDown ^ 2) 1 5 = q11EdgeS000G024082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36941149155 : Int) * (36941149155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07AtanDown ^ 2) = (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) := pow_two q11EdgeS000G024082P07AtanDown
  have hBridge8 : (q11EdgeS000G024082P07AtanDown ^ 2) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P07AtanDown ^ 2)) = N3.frac (-1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P07AtanH1 = N3.frac (164359697519204147682799141439371588762013432588116461900127831306729872036255360942760587058201397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5fb742168491e203
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P07AtanH2 = N3.frac (135937626225334868033852742086361762343612990515900208161486074129546713877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13db50595924f743
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1364648500891957214025 : Int) * (135937626225334868033852742086361762343612990515900208161486074129546713877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-37101415568642887205843311894641354131605211115267128598124165193682282951320469669164545304985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH2) = N3.frac (-37101415568642887205843311894641354131605211115267128598124165193682282951320469669164545304985) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-37101415568642887205843311894641354131605211115267128598124165193682282951320469669164545304985 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164359697519204147682799141439371588762013432588116461900127831306729872036255360942760587058201397 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH2)) = N3.frac (164359697519204147682799141439371588762013432588116461900127831306729872036255360942760587058201397) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164359697519204147682799141439371588762013432588116461900127831306729872036255360942760587058201397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164359697519204147682799141439371588762013432588116461900127831306729872036255360942760587058201397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH2)) = q11EdgeS000G024082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P07AtanDown ^ 2) 1 4 q11EdgeS000G024082P07AtanH2 q11EdgeS000G024082P07AtanH1 q11EdgeS000G024082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_273e493d47e23b92 : q11EdgeS000G024082P07AtanH0 = N3.frac (198758476207749748910430332457675614169667805281676834572081357087136646882635710727875292233727923193951557145703062658977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanH0_exact : hsum (-q11EdgeS000G024082P07AtanDown ^ 2) 0 6 = q11EdgeS000G024082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36941149155 : Int) * (36941149155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P07AtanDown ^ 2) = (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) := pow_two q11EdgeS000G024082P07AtanDown
  have hBridge8 : (q11EdgeS000G024082P07AtanDown ^ 2) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P07AtanDown ^ 2)) = N3.frac (-1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P07AtanH0 = N3.frac (198758476207749748910430332457675614169667805281676834572081357087136646882635710727875292233727923193951557145703062658977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_273e493d47e23b92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P07AtanH1 = N3.frac (164359697519204147682799141439371588762013432588116461900127831306729872036255360942760587058201397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5fb742168491e203
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1364648500891957214025 : Int) * (164359697519204147682799141439371588762013432588116461900127831306729872036255360942760587058201397 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-74764404942212493075443786556300153719540766173375915879413366493220012661061258607399968842689826612987096198494330975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH1) = N3.frac (-74764404942212493075443786556300153719540766173375915879413366493220012661061258607399968842689826612987096198494330975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-74764404942212493075443786556300153719540766173375915879413366493220012661061258607399968842689826612987096198494330975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198758476207749748910430332457675614169667805281676834572081357087136646882635710727875292233727923193951557145703062658977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH1)) = N3.frac (198758476207749748910430332457675614169667805281676834572081357087136646882635710727875292233727923193951557145703062658977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198758476207749748910430332457675614169667805281676834572081357087136646882635710727875292233727923193951557145703062658977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198758476207749748910430332457675614169667805281676834572081357087136646882635710727875292233727923193951557145703062658977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P07AtanDown ^ 2)) * q11EdgeS000G024082P07AtanH1)) = q11EdgeS000G024082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P07AtanDown ^ 2) 0 5 q11EdgeS000G024082P07AtanH1 q11EdgeS000G024082P07AtanH0 q11EdgeS000G024082P07AtanH1_exact hBridge33
theorem q11EdgeS000G024082P07AtanP0_exact : (q11EdgeS000G024082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G024082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d761b3f245fe6629 : q11EdgeS000G024082P07AtanP1 = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanP1_exact : (q11EdgeS000G024082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G024082P07AtanP1 = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d761b3f245fe6629
  have hBridge2 : q11EdgeS000G024082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36941149155 : Int) * (36941149155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P07AtanDown ^ 2) = (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) := pow_two q11EdgeS000G024082P07AtanDown
  have hBridge10 : (q11EdgeS000G024082P07AtanDown ^ 2) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1364648500891957214025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P07AtanP0 * (q11EdgeS000G024082P07AtanDown ^ 2)) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1364648500891957214025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1364648500891957214025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P07AtanP0 * (q11EdgeS000G024082P07AtanDown ^ 2)) = q11EdgeS000G024082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P07AtanDown ^ 2) 0 q11EdgeS000G024082P07AtanP0 q11EdgeS000G024082P07AtanP1 q11EdgeS000G024082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_37757cb18d7dcb06 : q11EdgeS000G024082P07AtanP2 = N3.frac (1862265530986666149162378096651239656700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanP2_exact : (q11EdgeS000G024082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G024082P07AtanP2 = N3.frac (1862265530986666149162378096651239656700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_37757cb18d7dcb06
  have hBridge2 : q11EdgeS000G024082P07AtanP1 = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d761b3f245fe6629
  have hBridge3 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36941149155 : Int) * (36941149155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P07AtanDown ^ 2) = (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) := pow_two q11EdgeS000G024082P07AtanDown
  have hBridge10 : (q11EdgeS000G024082P07AtanDown ^ 2) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1364648500891957214025 : Int) * (1364648500891957214025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1862265530986666149162378096651239656700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P07AtanP1 * (q11EdgeS000G024082P07AtanDown ^ 2)) = N3.frac (1862265530986666149162378096651239656700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1862265530986666149162378096651239656700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1862265530986666149162378096651239656700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P07AtanP1 * (q11EdgeS000G024082P07AtanDown ^ 2)) = q11EdgeS000G024082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P07AtanDown ^ 2) 1 q11EdgeS000G024082P07AtanP1 q11EdgeS000G024082P07AtanP2 q11EdgeS000G024082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c8b610bd5c383179 : q11EdgeS000G024082P07AtanP3 = N3.frac (2541337865123718655248869573857619075089744761565786898476265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanP3_exact : (q11EdgeS000G024082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G024082P07AtanP3 = N3.frac (2541337865123718655248869573857619075089744761565786898476265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c8b610bd5c383179
  have hBridge2 : q11EdgeS000G024082P07AtanP2 = N3.frac (1862265530986666149162378096651239656700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_37757cb18d7dcb06
  have hBridge3 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36941149155 : Int) * (36941149155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P07AtanDown ^ 2) = (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) := pow_two q11EdgeS000G024082P07AtanDown
  have hBridge10 : (q11EdgeS000G024082P07AtanDown ^ 2) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1862265530986666149162378096651239656700625 : Int) * (1364648500891957214025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2541337865123718655248869573857619075089744761565786898476265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P07AtanP2 * (q11EdgeS000G024082P07AtanDown ^ 2)) = N3.frac (2541337865123718655248869573857619075089744761565786898476265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2541337865123718655248869573857619075089744761565786898476265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2541337865123718655248869573857619075089744761565786898476265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P07AtanP2 * (q11EdgeS000G024082P07AtanDown ^ 2)) = q11EdgeS000G024082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P07AtanDown ^ 2) 2 q11EdgeS000G024082P07AtanP2 q11EdgeS000G024082P07AtanP3 q11EdgeS000G024082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_85f9bfb85cd02603 : q11EdgeS000G024082P07AtanP4 = N3.frac (3468032907901049619379380294344140232521238436490354756699845349479547904460875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanP4_exact : (q11EdgeS000G024082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G024082P07AtanP4 = N3.frac (3468032907901049619379380294344140232521238436490354756699845349479547904460875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_85f9bfb85cd02603
  have hBridge2 : q11EdgeS000G024082P07AtanP3 = N3.frac (2541337865123718655248869573857619075089744761565786898476265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c8b610bd5c383179
  have hBridge3 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36941149155 : Int) * (36941149155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P07AtanDown ^ 2) = (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) := pow_two q11EdgeS000G024082P07AtanDown
  have hBridge10 : (q11EdgeS000G024082P07AtanDown ^ 2) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2541337865123718655248869573857619075089744761565786898476265625 : Int) * (1364648500891957214025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3468032907901049619379380294344140232521238436490354756699845349479547904460875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P07AtanP3 * (q11EdgeS000G024082P07AtanDown ^ 2)) = N3.frac (3468032907901049619379380294344140232521238436490354756699845349479547904460875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3468032907901049619379380294344140232521238436490354756699845349479547904460875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3468032907901049619379380294344140232521238436490354756699845349479547904460875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P07AtanP3 * (q11EdgeS000G024082P07AtanDown ^ 2)) = q11EdgeS000G024082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P07AtanDown ^ 2) 3 q11EdgeS000G024082P07AtanP3 q11EdgeS000G024082P07AtanP4 q11EdgeS000G024082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e16c42edf86ffd7e : q11EdgeS000G024082P07AtanP5 = N3.frac (4732645908811142482190081878481208148973943036882467420652992633969141589570806943082769595534558603515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanP5_exact : (q11EdgeS000G024082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G024082P07AtanP5 = N3.frac (4732645908811142482190081878481208148973943036882467420652992633969141589570806943082769595534558603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e16c42edf86ffd7e
  have hBridge2 : q11EdgeS000G024082P07AtanP4 = N3.frac (3468032907901049619379380294344140232521238436490354756699845349479547904460875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_85f9bfb85cd02603
  have hBridge3 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36941149155 : Int) * (36941149155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P07AtanDown ^ 2) = (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) := pow_two q11EdgeS000G024082P07AtanDown
  have hBridge10 : (q11EdgeS000G024082P07AtanDown ^ 2) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3468032907901049619379380294344140232521238436490354756699845349479547904460875390625 : Int) * (1364648500891957214025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4732645908811142482190081878481208148973943036882467420652992633969141589570806943082769595534558603515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P07AtanP4 * (q11EdgeS000G024082P07AtanDown ^ 2)) = N3.frac (4732645908811142482190081878481208148973943036882467420652992633969141589570806943082769595534558603515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4732645908811142482190081878481208148973943036882467420652992633969141589570806943082769595534558603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4732645908811142482190081878481208148973943036882467420652992633969141589570806943082769595534558603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P07AtanP4 * (q11EdgeS000G024082P07AtanDown ^ 2)) = q11EdgeS000G024082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P07AtanDown ^ 2) 4 q11EdgeS000G024082P07AtanP4 q11EdgeS000G024082P07AtanP5 q11EdgeS000G024082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d43d270eec60b596 : q11EdgeS000G024082P07AtanP6 = N3.frac (6458398144711580031396972798638151591501804923242029235389708880350509172569379448721823860815076009863673355412391445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanP6_exact : (q11EdgeS000G024082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G024082P07AtanP6 = N3.frac (6458398144711580031396972798638151591501804923242029235389708880350509172569379448721823860815076009863673355412391445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d43d270eec60b596
  have hBridge2 : q11EdgeS000G024082P07AtanP5 = N3.frac (4732645908811142482190081878481208148973943036882467420652992633969141589570806943082769595534558603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e16c42edf86ffd7e
  have hBridge3 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36941149155 : Int) * (36941149155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1364648500891957214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P07AtanDown ^ 2) = (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanDown) := pow_two q11EdgeS000G024082P07AtanDown
  have hBridge10 : (q11EdgeS000G024082P07AtanDown ^ 2) = N3.frac (1364648500891957214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4732645908811142482190081878481208148973943036882467420652992633969141589570806943082769595534558603515625 : Int) * (1364648500891957214025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6458398144711580031396972798638151591501804923242029235389708880350509172569379448721823860815076009863673355412391445556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P07AtanP5 * (q11EdgeS000G024082P07AtanDown ^ 2)) = N3.frac (6458398144711580031396972798638151591501804923242029235389708880350509172569379448721823860815076009863673355412391445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6458398144711580031396972798638151591501804923242029235389708880350509172569379448721823860815076009863673355412391445556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6458398144711580031396972798638151591501804923242029235389708880350509172569379448721823860815076009863673355412391445556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P07AtanP5 * (q11EdgeS000G024082P07AtanDown ^ 2)) = q11EdgeS000G024082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P07AtanDown ^ 2) 5 q11EdgeS000G024082P07AtanP5 q11EdgeS000G024082P07AtanP6 q11EdgeS000G024082P07AtanP5_exact hBridge19
def q11EdgeS000G024082P07AtanSeries : QI := ⟨((115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905 : Rat) / (1001 * 2 ^ 520)), ((115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G024082P07AtanShifted : QI := ⟨((115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905 : Rat) / (1001 * 2 ^ 520)), ((115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G024082P07AtanPositive : QI := ⟨((503692453373404782904491383590512956685086840364877217391843469895358677626681464294587502573201961487279722041010053304876617779001526561121249806426143352401719478883843673 : Rat) / (95462799072265625 * 2 ^ 520)), ((503692453373702793764246602510236405963697132810816364677739808749507828059134860645785037443149542504102636607352546355056174451965884893319218245643227315420801215047795111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G024082P07AtanValue : QI := ⟨((105636347967 : Rat) / 68719476736), ((845090783737 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f01952b83990e5da : q11EdgeS000G024082P07AtanSeries.lo = N3.frac (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22b39c627ecdaff9 : q11EdgeS000G024082P07AtanSeries.hi = N3.frac (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanSeries_exact : atser q11EdgeS000G024082P07AtanRatio = q11EdgeS000G024082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082P07AtanRatio q11EdgeS000G024082P07AtanDown q11EdgeS000G024082P07AtanUp q11EdgeS000G024082P07AtanH0 q11EdgeS000G024082P07AtanP6 q11EdgeS000G024082P07AtanSeries
    q11EdgeS000G024082P07AtanDown_exact q11EdgeS000G024082P07AtanUp_exact q11EdgeS000G024082P07AtanH0_exact q11EdgeS000G024082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P07AtanDown = N3.frac (36941149155) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082P07AtanUp = N3.frac (9235287289) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G024082P07AtanH0 = N3.frac (198758476207749748910430332457675614169667805281676834572081357087136646882635710727875292233727923193951557145703062658977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_273e493d47e23b92
  have hBridge7 : q11EdgeS000G024082P07AtanP6 = N3.frac (6458398144711580031396972798638151591501804923242029235389708880350509172569379448721823860815076009863673355412391445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d43d270eec60b596
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (36941149155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36941149155 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (36941149155 : Int) * (198758476207749748910430332457675614169667805281676834572081357087136646882635710727875292233727923193951557145703062658977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (7342366515411002241414005646555232587647929871711920734435518010950731204358011569527874786645356332396148466363922905025580256714435 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanH0) = N3.frac (7342366515411002241414005646555232587647929871711920734435518010950731204358011569527874786645356332396148466363922905025580256714435) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36941149155 : Int) * (6458398144711580031396972798638151591501804923242029235389708880350509172569379448721823860815076009863673355412391445556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (238580649166165752395555155169969738815168806121197128149401840301056208024081080801024569346007682753036208638488478925553923328857421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanP6) = N3.frac (238580649166165752395555155169969738815168806121197128149401840301056208024081080801024569346007682753036208638488478925553923328857421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (238580649166165752395555155169969738815168806121197128149401840301056208024081080801024569346007682753036208638488478925553923328857421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (238580649166165752395555155169969738815168806121197128149401840301056208024081080801024569346007682753036208638488478925553923328857421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanP6) / (13 : Rat)) = N3.frac (238580649166165752395555155169969738815168806121197128149401840301056208024081080801024569346007682753036208638488478925553923328857421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((7342366515411002241414005646555232587647929871711920734435518010950731204358011569527874786645356332396148466363922905025580256714435 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (238580649166165752395555155169969738815168806121197128149401840301056208024081080801024569346007682753036208638488478925553923328857421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanH0) - ((q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanP6) / (13 : Rat))) = N3.frac (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((7342366515411002241414005646555232587647929871711920734435518010950731204358011569527874786645356332396148466363922905025580256714435 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (238580649166165752395555155169969738815168806121197128149401840301056208024081080801024569346007682753036208638488478925553923328857421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (115392893948205310833275355141127225454591284926082682745771167870937377498525287422432361457916280455418257347577393660760097179228396461379886013121438541655 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanH0) + ((q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanP6) / (13 : Rat))) = N3.frac (115392893948205310833275355141127225454591284926082682745771167870937377498525287422432361457916280455418257347577393660760097179228396461379886013121438541655) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9235287289 : Int) * 1099511627776 - (36941149155 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G024082P07AtanUp - q11EdgeS000G024082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((115392893948205310833275355141127225454591284926082682745771167870937377498525287422432361457916280455418257347577393660760097179228396461379886013121438541655 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanH0) + ((q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P07AtanUp - q11EdgeS000G024082P07AtanDown)) = N3.frac (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082P07AtanSeries.lo = N3.frac (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f01952b83990e5da
  have hBridge52 : q11EdgeS000G024082P07AtanSeries.hi = N3.frac (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22b39c627ecdaff9
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanH0) - ((q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanP6) / (13 : Rat))) = q11EdgeS000G024082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanH0) + ((q11EdgeS000G024082P07AtanDown * q11EdgeS000G024082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P07AtanUp - q11EdgeS000G024082P07AtanDown)) = q11EdgeS000G024082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5755b47c15538383 : q11EdgeS000G024082P07AtanShifted.lo = N3.frac (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8986c6bc0b876452 : q11EdgeS000G024082P07AtanShifted.hi = N3.frac (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanShifted_exact : atanS q11EdgeS000G024082P07AtanReduced = q11EdgeS000G024082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082P07AtanReduced q11EdgeS000G024082P07AtanRatio q11EdgeS000G024082P07AtanIndex q11EdgeS000G024082P07AtanSeries q11EdgeS000G024082P07AtanShifted
    q11EdgeS000G024082P07AtanIndex_exact q11EdgeS000G024082P07AtanRatio_exact q11EdgeS000G024082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P07AtanSeries.lo = N3.frac (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f01952b83990e5da
  have hBridge5 : q11EdgeS000G024082P07AtanSeries.hi = N3.frac (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22b39c627ecdaff9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082P07AtanSeries.lo) = N3.frac (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082P07AtanSeries.hi) = N3.frac (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082P07AtanShifted.lo = N3.frac (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5755b47c15538383
  have hBridge17 : q11EdgeS000G024082P07AtanShifted.hi = N3.frac (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8986c6bc0b876452
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082P07AtanSeries.lo) = q11EdgeS000G024082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082P07AtanSeries.hi) = q11EdgeS000G024082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_adf3bf86037a374c : q11EdgeS000G024082P07AtanPositive.lo = N3.frac (503692453373404782904491383590512956685086840364877217391843469895358677626681464294587502573201961487279722041010053304876617779001526561121249806426143352401719478883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21a195ae9a622f51 : q11EdgeS000G024082P07AtanPositive.hi = N3.frac (503692453373702793764246602510236405963697132810816364677739808749507828059134860645785037443149542504102636607352546355056174451965884893319218245643227315420801215047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P07AtanPositive_exact : atanP q11EdgeS000G024082P07AtanMagnitude = q11EdgeS000G024082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082P07AtanMagnitude q11EdgeS000G024082P07AtanReduced q11EdgeS000G024082P07AtanShifted q11EdgeS000G024082P07AtanPositive
    q11EdgeS000G024082P07AtanReduced_exact q11EdgeS000G024082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P07AtanMagnitude = N3.frac (800593503762133625387) (26898163956250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26898163956250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26898163956249999999 rfl
  have hInt7 : (1 : Int) * 26898163956250000000 < (800593503762133625387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773695339805883625386 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082P07AtanShifted.lo = N3.frac (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5755b47c15538383
  have hBridge24 : q11EdgeS000G024082P07AtanShifted.hi = N3.frac (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8986c6bc0b876452
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (115392893951330181132141663364740204281614244398137029486578803992947393615110284532990946843656706864584812810708380418812625208746739885034853586713035007831 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503692453373404782904491383590512956685086840364877217391843469895358677626681464294587502573201961487279722041010053304876617779001526561121249806426143352401719478883843673 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P07AtanShifted.hi) = N3.frac (503692453373404782904491383590512956685086840364877217391843469895358677626681464294587502573201961487279722041010053304876617779001526561121249806426143352401719478883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (115392893948205310796533935169537699585675791029907342968235171728273019763517404016069705422207794012060473668292210516792521048901170706844581820477395572905 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503692453373702793764246602510236405963697132810816364677739808749507828059134860645785037443149542504102636607352546355056174451965884893319218245643227315420801215047795111 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P07AtanShifted.lo) = N3.frac (503692453373702793764246602510236405963697132810816364677739808749507828059134860645785037443149542504102636607352546355056174451965884893319218245643227315420801215047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082P07AtanPositive.lo = N3.frac (503692453373404782904491383590512956685086840364877217391843469895358677626681464294587502573201961487279722041010053304876617779001526561121249806426143352401719478883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adf3bf86037a374c
  have hBridge46 : q11EdgeS000G024082P07AtanPositive.hi = N3.frac (503692453373702793764246602510236405963697132810816364677739808749507828059134860645785037443149542504102636607352546355056174451965884893319218245643227315420801215047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21a195ae9a622f51
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (503692453373404782904491383590512956685086840364877217391843469895358677626681464294587502573201961487279722041010053304876617779001526561121249806426143352401719478883843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503692453373404782904491383590512956685086840364877217391843469895358677626681464294587502573201961487279722041010053304876617779001526561121249806426143352401719478883843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P07AtanShifted.hi) = q11EdgeS000G024082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (503692453373702793764246602510236405963697132810816364677739808749507828059134860645785037443149542504102636607352546355056174451965884893319218245643227315420801215047795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503692453373702793764246602510236405963697132810816364677739808749507828059134860645785037443149542504102636607352546355056174451965884893319218245643227315420801215047795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P07AtanShifted.lo) = q11EdgeS000G024082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082P07AtanValue_exact : atanI q11EdgeS000G024082P07AtanArgument = q11EdgeS000G024082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082P07AtanArgument q11EdgeS000G024082P07AtanMagnitude q11EdgeS000G024082P07AtanPositive q11EdgeS000G024082P07AtanValue
    q11EdgeS000G024082P07AtanMagnitude_exact q11EdgeS000G024082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P07AtanArgument = N3.frac (800593503762133625387) (26898163956250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26898163956250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26898163956249999999 rfl
  have hInt7 : (0 : Int) * 26898163956250000000 ≤ (800593503762133625387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800593503762133625387 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P07AtanPositive.lo = N3.frac (503692453373404782904491383590512956685086840364877217391843469895358677626681464294587502573201961487279722041010053304876617779001526561121249806426143352401719478883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adf3bf86037a374c
  have hBridge10 : q11EdgeS000G024082P07AtanPositive.hi = N3.frac (503692453373702793764246602510236405963697132810816364677739808749507828059134860645785037443149542504102636607352546355056174451965884893319218245643227315420801215047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21a195ae9a622f51
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1690181567472 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (503692453373404782904491383590512956685086840364877217391843469895358677626681464294587502573201961487279722041010053304876617779001526561121249806426143352401719478883843673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16672194038976579606261151151772965291426118400748151252555710411644839805130943410739126322029092871249172744253805416886076300667482483802724557951236088901416527748661248 rfl
  have hInt13 : (503692453373404782904491383590512956685086840364877217391843469895358677626681464294587502573201961487279722041010053304876617779001526561121249806426143352401719478883843673 : Int) * 1099511627776 < ((1690181567472 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 310994205811427221582059137500669709845459750408162634174721755534778153214976979533076209919793913259554584336914957691136571079575645360835461053745301511098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G024082P07AtanPositive.lo) = N3.frac (1690181567472) 1099511627776 := root129_rdn_cert (1690181567472 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1690181567474 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (503692453373702793764246602510236405963697132810816364677739808749507828059134860645785037443149542504102636607352546355056174451965884893319218245643227315420801215047795111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16672199692958781754302850581505876536488562949133346549685287939550006149923552241509057680806121516261091983976648877947949986761185123014642153430245567319828135344603135 rfl
  have hInt17 : (503692453373702793764246602510236405963697132810816364677739808749507828059134860645785037443149542504102636607352546355056174451965884893319218245643227315420801215047795111 : Int) * 1099511627776 ≤ (1690181567474 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 310994200157445019434017438070936798600397305859777438877592178006872986870184370702306278561016884614542665097192114230074697393481942721623543458266292032680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G024082P07AtanPositive.hi) = N3.frac (1690181567474) 1099511627776 := root129_rup_cert (1690181567474 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082P07AtanValue.lo = N3.frac (105636347967) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G024082P07AtanValue.hi = N3.frac (845090783737) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690181567472 : Int) * 68719476736 = (105636347967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082P07AtanPositive.lo) = q11EdgeS000G024082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690181567474 : Int) * 549755813888 = (845090783737 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082P07AtanPositive.hi) = q11EdgeS000G024082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082P07 : EV := ⟨⟨((-986306155407 : Rat) / 1099511627776), ((-986306155405 : Rat) / 1099511627776)⟩, ⟨((136236438075 : Rat) / 549755813888), ((272472876151 : Rat) / 1099511627776)⟩, ⟨((105636347967 : Rat) / 68719476736), ((845090783737 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G024082P07AtU_exact : edge q11EdgeS000G024082P07U q11EdgeS000G024082Y = q11EdgeS000G024082P07 := by
  refine q11Edge082_exact q11EdgeS000G024082P07U q11EdgeS000G024082Y q11EdgeS000G024082P07LogArgument q11EdgeS000G024082P07AtanArgument q11EdgeS000G024082P07LogValue q11EdgeS000G024082P07AtanValue q11EdgeS000G024082P07
    q11EdgeS000G024082P07LogArgument_exact q11EdgeS000G024082P07AtanArgument_exact q11EdgeS000G024082P07LogValue_exact q11EdgeS000G024082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P07U = N3.frac (800593503762133625387) (625220746736093455625) := rfl
  have hBridge5 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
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
  have hInt17 : 0 < (625220746736093455625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625220746736093455624 rfl
  have hInt18 : (0 : Int) * 625220746736093455625 ≤ (800593503762133625387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800593503762133625387 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082P07LogValue.lo = N3.frac (136236438075) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G024082P07LogValue.hi = N3.frac (272472876151) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (136236438075 : Int) * (549755813888 : Int) = (136236438075 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.lo) = N3.frac (136236438075) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272472876151 : Int) * (1099511627776 : Int) = (272472876151 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.hi) = N3.frac (272472876151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082P07AtanValue.lo = N3.frac (105636347967) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G024082P07AtanValue.hi = N3.frac (845090783737) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((136236438075 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413519375813 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.lo) - (1 : Rat)) = N3.frac (-413519375813) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625220746736093455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343718740481564177242752286720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800593503762133625387 : Int) * (-413519375813 : Int) * (343718740481564177242752286720000 : Int) = (-331060925955660163995131010564631 : Int) * 625220746736093455625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.lo) - (1 : Rat))) = N3.frac (-331060925955660163995131010564631) (343718740481564177242752286720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537060532002444026941800448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (105636347967 : Int) * (537060532002444026941800448 : Int) = (35517797591948029555546875 : Int) * 1000353194777749529 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082P07AtanValue.lo) = N3.frac (35517797591948029555546875) (537060532002444026941800448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343718740481564177242752286720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537060532002444026941800448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343718740481564177242752286720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-331060925955660163995131010564631 : Int) * 537060532002444026941800448 + (35517797591948029555546875 : Int) * 343718740481564177242752286720000) * (343718740481564177242752286720000 : Int) = (-308329535496813425079581010564631 : Int) * 343718740481564177242752286720000 * 537060532002444026941800448 := rfl
  have hBridge57 : ((q11EdgeS000G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P07AtanValue.lo)) = N3.frac (-308329535496813425079581010564631) (343718740481564177242752286720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272472876151 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827038751625 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827038751625) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625220746736093455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499499847705026835884036587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800593503762133625387 : Int) * (-827038751625 : Int) * (5499499847705026835884036587520 : Int) = (-5296974815284157875891999100031 : Int) * 625220746736093455625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.hi) - (1 : Rat))) = N3.frac (-5296974815284157875891999100031) (5499499847705026835884036587520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (845090783737 : Int) * (4296484256019552215534403584 : Int) = (284142380735920463493828125 : Int) * 1000353194777749529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082P07AtanValue.hi) = N3.frac (284142380735920463493828125) (4296484256019552215534403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499499847705026835884036587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499499847705026835884036587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5296974815284157875891999100031 : Int) * 4296484256019552215534403584 + (284142380735920463493828125 : Int) * 5499499847705026835884036587520) * (5499499847705026835884036587520 : Int) = (-4933272567942179682619899100031 : Int) * 5499499847705026835884036587520 * 4296484256019552215534403584 := rfl
  have hBridge77 : ((q11EdgeS000G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P07AtanValue.hi)) = N3.frac (-4933272567942179682619899100031) (5499499847705026835884036587520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343718740481564177242752286720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-986306155407 : Int) * 343718740481564177242752286720000 ≤ (-308329535496813425079581010564631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188637547814190404084458632249344 rfl
  have hInt80 : (-308329535496813425079581010564631 : Int) * 1099511627776 < ((-986306155407 : Int)+1) * 343718740481564177242752286720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155081192667373773158293654470655 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P07AtanValue.lo))) = N3.frac (-986306155407) 1099511627776 := root129_rdn_cert (-986306155407 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499499847705026835884036587520 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-986306155405 : Int)-1) * 5499499847705026835884036587520 < (-4933272567942179682619899100031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5033993353960732121128778072063 rfl
  have hInt84 : (-4933272567942179682619899100031 : Int) * 1099511627776 ≤ (-986306155405 : Int) * 5499499847705026835884036587520 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 465506493744294714755258515456 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P07AtanValue.hi))) = N3.frac (-986306155405) 1099511627776 := root129_rup_cert (-986306155405 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082P07.g.lo = N3.frac (-986306155407) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-986306155407 : Int) * 1099511627776 = (-986306155407 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P07AtanValue.lo))) = q11EdgeS000G024082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082P07.g.hi = N3.frac (-986306155405) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-986306155405 : Int) * 1099511627776 = (-986306155405 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P07AtanValue.hi))) = q11EdgeS000G024082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082P07.l.lo = N3.frac (136236438075) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (136236438075 : Int) * 549755813888 = (136236438075 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.lo) = q11EdgeS000G024082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082P07.l.hi = N3.frac (272472876151) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272472876151 : Int) * 1099511627776 = (272472876151 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P07LogValue.hi) = q11EdgeS000G024082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082P07.a.lo = N3.frac (105636347967) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (105636347967 : Int) * 68719476736 = (105636347967 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G024082P07AtanValue.lo = q11EdgeS000G024082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082P07.a.hi = N3.frac (845090783737) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (845090783737 : Int) * 549755813888 = (845090783737 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G024082P07AtanValue.hi = q11EdgeS000G024082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082P07_exact : edge (q11EdgeS000G024082X - pinnedEdge 7) q11EdgeS000G024082Y = q11EdgeS000G024082P07 := by
  rw [q11EdgeS000G024082P07U_exact]
  exact q11EdgeS000G024082P07AtU_exact

end Li2Lean.P0.Q11Data
end
