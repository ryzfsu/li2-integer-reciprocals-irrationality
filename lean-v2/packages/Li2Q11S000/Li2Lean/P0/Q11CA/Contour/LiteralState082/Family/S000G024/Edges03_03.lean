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
def q11EdgeS000G024082P03U : Rat := ((2226407754260360706399 : Rat) / 1250441493472186911250)
def q11EdgeS000G024082P03LogArgument : Rat := ((4959785533127531933802745983128586279547201 : Rat) / 1563603928596953261779977471655815376562500)
def q11EdgeS000G024082P03AtanArgument : Rat := ((2226407754260360706399 : Rat) / 53796327912500000000)
theorem q11EdgeS000G024082P03U_exact : q11EdgeS000G024082X - pinnedEdge 3 = q11EdgeS000G024082P03U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250441493472186911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 32 - (20 : Int) * 5001765973888747645000) * (1250441493472186911250 : Int) = (2226407754260360706399 : Int) * 5001765973888747645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G024082X - pinnedEdge 3) = N3.frac (2226407754260360706399) (1250441493472186911250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082P03U = N3.frac (2226407754260360706399) (1250441493472186911250) := rfl
  have hInt9 : (1250441493472186911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250441493472186911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226407754260360706399 : Int) * 1250441493472186911250 = (2226407754260360706399 : Int) * 1250441493472186911250 := rfl
  have hBridge12 : (q11EdgeS000G024082X - pinnedEdge 3) = q11EdgeS000G024082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082P03LogArgument_exact : q11EdgeS000G024082P03U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082P03LogArgument := by
  have hBridge1 : q11EdgeS000G024082P03U = N3.frac (2226407754260360706399) (1250441493472186911250) := rfl
  have hInt2 : (1250441493472186911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250441493472186911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563603928596953261779977471655815376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226407754260360706399 : Int) * (2226407754260360706399 : Int) * (1563603928596953261779977471655815376562500 : Int) = (4956891488230662707195089733128586279547201 : Int) * 1250441493472186911250 * 1250441493472186911250 := rfl
  have hBridge6 : (q11EdgeS000G024082P03U * q11EdgeS000G024082P03U) = N3.frac (4956891488230662707195089733128586279547201) (1563603928596953261779977471655815376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03U ^ 2) = (q11EdgeS000G024082P03U * q11EdgeS000G024082P03U) := pow_two q11EdgeS000G024082P03U
  have hBridge8 : (q11EdgeS000G024082P03U ^ 2) = N3.frac (4956891488230662707195089733128586279547201) (1563603928596953261779977471655815376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt10 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000706514302050087539185581859721841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43037062330000000 : Int) * (43037062330000000 : Int) * (1000706514302050087539185581859721841 : Int) = (1852188733996305028900000000000000 : Int) * 1000353194777749529 * 1000353194777749529 := rfl
  have hBridge14 : (q11EdgeS000G024082Y * q11EdgeS000G024082Y) = N3.frac (1852188733996305028900000000000000) (1000706514302050087539185581859721841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G024082Y ^ 2) = (q11EdgeS000G024082Y * q11EdgeS000G024082Y) := pow_two q11EdgeS000G024082Y
  have hBridge16 : (q11EdgeS000G024082Y ^ 2) = N3.frac (1852188733996305028900000000000000) (1000706514302050087539185581859721841) := hBridge15.trans hBridge14
  have hInt17 : (1563603928596953261779977471655815376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000706514302050087539185581859721841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563603928596953261779977471655815376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4956891488230662707195089733128586279547201 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 1563603928596953261779977471655815376562500) * (1563603928596953261779977471655815376562500 : Int) = (4959785533127531933802745983128586279547201 : Int) * 1563603928596953261779977471655815376562500 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082P03U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (4959785533127531933802745983128586279547201) (1563603928596953261779977471655815376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082P03LogArgument = N3.frac (4959785533127531933802745983128586279547201) (1563603928596953261779977471655815376562500) := rfl
  have hInt23 : (1563603928596953261779977471655815376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563603928596953261779977471655815376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4959785533127531933802745983128586279547201 : Int) * 1563603928596953261779977471655815376562500 = (4959785533127531933802745983128586279547201 : Int) * 1563603928596953261779977471655815376562500 := rfl
  have hBridge26 : ((q11EdgeS000G024082P03U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082P03AtanArgument_exact : q11EdgeS000G024082P03U / q11EdgeS000G024082Y = q11EdgeS000G024082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G024082P03U = N3.frac (2226407754260360706399) (1250441493472186911250) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (1250441493472186911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53796327912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226407754260360706399 : Int) * 1000353194777749529 * (53796327912500000000 : Int) = (2226407754260360706399 : Int) * 1250441493472186911250 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082P03U / q11EdgeS000G024082Y) = N3.frac (2226407754260360706399) (53796327912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082P03AtanArgument = N3.frac (2226407754260360706399) (53796327912500000000) := rfl
  have hInt10 : (53796327912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53796327912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2226407754260360706399 : Int) * 53796327912500000000 = (2226407754260360706399 : Int) * 53796327912500000000 := rfl
  have hBridge13 : (q11EdgeS000G024082P03U / q11EdgeS000G024082Y) = q11EdgeS000G024082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082P03LogK : Int := 2
def q11EdgeS000G024082P03LogDown : Rat := ((871918675377 : Rat) / 1099511627776)
def q11EdgeS000G024082P03LogUp : Rat := ((435959337689 : Rat) / 549755813888)
def q11EdgeS000G024082P03LogY : Rat := ((-227592952399 : Rat) / 1971430303153)
theorem q11EdgeS000G024082P03LogK_exact : logRed q11EdgeS000G024082P03LogArgument = q11EdgeS000G024082P03LogK := by
  have hBridge1 : q11EdgeS000G024082P03LogArgument = N3.frac (4959785533127531933802745983128586279547201) (1563603928596953261779977471655815376562500) := rfl
  have hInt2 : (1563603928596953261779977471655815376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-461408893415254295611861412653495604394699 : Int) * 4959785533127531933802745983128586279547201 + (1463599005197473119453743356319414302901299 : Int) * 1563603928596953261779977471655815376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082P03LogArgument.num = (4959785533127531933802745983128586279547201 : Int) ∧ q11EdgeS000G024082P03LogArgument.den = (1563603928596953261779977471655815376562500 : Nat) := N3.canonical hInt2 (-461408893415254295611861412653495604394699) (1463599005197473119453743356319414302901299) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4959785533127531933802745983128586279547201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4959785533127531933802745983128586279547201 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4959785533127531933802745983128586279547201 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563603928596953261779977471655815376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563603928596953261779977471655815376562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563603928596953261779977471655815376562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563603928596953261779977471655815376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3127207857193906523559954943311630753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4959785533127531933802745983128586279547201 : Int) * 1 * (3127207857193906523559954943311630753125000 : Int) = (4959785533127531933802745983128586279547201 : Int) * 1563603928596953261779977471655815376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082P03LogArgument / pow2z (1 : Int)) = N3.frac (4959785533127531933802745983128586279547201) (3127207857193906523559954943311630753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3127207857193906523559954943311630753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127207857193906523559954943311630753124999 rfl
  have hInt41 : (4 : Int) * 3127207857193906523559954943311630753125000 < (4959785533127531933802745983128586279547201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2370525170606969707168418176139235826141602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G024082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G024082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4959785533127531933802745983128586279547201 : Int) - (Nat.log2 1563603928596953261779977471655815376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G024082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G024082P03LogDown_exact : rdn (q11EdgeS000G024082P03LogArgument / pow2z q11EdgeS000G024082P03LogK) = q11EdgeS000G024082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G024082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P03LogArgument = N3.frac (4959785533127531933802745983128586279547201) (1563603928596953261779977471655815376562500) := rfl
  have hInt10 : (1563603928596953261779977471655815376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4959785533127531933802745983128586279547201 : Int) * 1 * (6254415714387813047119909886623261506250000 : Int) = (4959785533127531933802745983128586279547201 : Int) * 1563603928596953261779977471655815376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P03LogArgument / pow2z q11EdgeS000G024082P03LogK) = N3.frac (4959785533127531933802745983128586279547201) (6254415714387813047119909886623261506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6254415714387813047119909886623261506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871918675377 : Int) * 6254415714387813047119909886623261506250000 ≤ (4959785533127531933802745983128586279547201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2793496220168400380196909377628941128404976 rfl
  have hInt18 : (4959785533127531933802745983128586279547201 : Int) * 1099511627776 < ((871918675377 : Int)+1) * 6254415714387813047119909886623261506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3460919494219412666923000508994320377845023 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082P03LogArgument / pow2z q11EdgeS000G024082P03LogK)) = N3.frac (871918675377) 1099511627776 := root129_rdn_cert (871918675377 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P03LogDown = N3.frac (871918675377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871918675377 : Int) * 1099511627776 = (871918675377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082P03LogArgument / pow2z q11EdgeS000G024082P03LogK)) = q11EdgeS000G024082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P03LogUp_exact : rup (q11EdgeS000G024082P03LogArgument / pow2z q11EdgeS000G024082P03LogK) = q11EdgeS000G024082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G024082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P03LogArgument = N3.frac (4959785533127531933802745983128586279547201) (1563603928596953261779977471655815376562500) := rfl
  have hInt10 : (1563603928596953261779977471655815376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4959785533127531933802745983128586279547201 : Int) * 1 * (6254415714387813047119909886623261506250000 : Int) = (4959785533127531933802745983128586279547201 : Int) * 1563603928596953261779977471655815376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P03LogArgument / pow2z q11EdgeS000G024082P03LogK) = N3.frac (4959785533127531933802745983128586279547201) (6254415714387813047119909886623261506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6254415714387813047119909886623261506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871918675378 : Int)-1) * 6254415714387813047119909886623261506250000 < (4959785533127531933802745983128586279547201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2793496220168400380196909377628941128404975 rfl
  have hInt18 : (4959785533127531933802745983128586279547201 : Int) * 1099511627776 ≤ (871918675378 : Int) * 6254415714387813047119909886623261506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3460919494219412666923000508994320377845024 rfl
  have hBridge19 : (rup (q11EdgeS000G024082P03LogArgument / pow2z q11EdgeS000G024082P03LogK)) = N3.frac (871918675378) 1099511627776 := root129_rup_cert (871918675378 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P03LogUp = N3.frac (435959337689) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871918675378 : Int) * 549755813888 = (435959337689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082P03LogArgument / pow2z q11EdgeS000G024082P03LogK)) = q11EdgeS000G024082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P03LogY_exact : logCoordinate q11EdgeS000G024082P03LogDown = q11EdgeS000G024082P03LogY := by
  have hBridge1 : q11EdgeS000G024082P03LogDown = N3.frac (871918675377) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((871918675377 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227592952399 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082P03LogDown - (1 : Rat)) = N3.frac (-227592952399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((871918675377 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971430303153 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082P03LogDown + (1 : Rat)) = N3.frac (1971430303153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227592952399 : Int) * 1099511627776 * (1971430303153 : Int) = (-227592952399 : Int) * 1099511627776 * (1971430303153 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082P03LogDown - (1 : Rat)) / (q11EdgeS000G024082P03LogDown + (1 : Rat))) = N3.frac (-227592952399) (1971430303153) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082P03LogDown = ((q11EdgeS000G024082P03LogDown - (1 : Rat)) / (q11EdgeS000G024082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082P03LogDown = N3.frac (-227592952399) (1971430303153) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt23 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227592952399 : Int) * 1971430303153 = (-227592952399 : Int) * 1971430303153 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082P03LogDown = q11EdgeS000G024082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082P03LogH0 : Rat := ((3086442088439898167254456421892381685999924308852313133626415948519011401119430586640969458212316778184452446678255953859679212 : Rat) / 3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785)
def q11EdgeS000G024082P03LogH1 : Rat := ((265659665076381723901224505775463592697318938524607869034357472080316395564344471378905172673109629027 : Rat) / 790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865)
def q11EdgeS000G024082P03LogH2 : Rat := ((41075186731359669654675728391811468553651539136251550171320573315311355384672 : Rat) / 203419136393376305700610975233960149868105874189161934747709029152416140418985)
def q11EdgeS000G024082P03LogH3 : Rat := ((1511082598690101741532895350916808204942874490800175 : Rat) / 10467885078880676150687425246086152788792051696559733)
def q11EdgeS000G024082P03LogH4 : Rat := ((43218098809924465617852308 : Rat) / 384767206578803018692399491)
def q11EdgeS000G024082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P03LogP1 : Rat := ((51798551981693479855201 : Rat) / 3886537440189929481741409)
def q11EdgeS000G024082P03LogP2 : Rat := ((2683089987400201529016291617715931599926750401 : Rat) / 15105173273998089683531638161740480214707145305281)
def q11EdgeS000G024082P03LogP3 : Rat := ((138980176183910642806579605826893700181669910730879117511291948685601 : Rat) / 58706821469949871775068102520623419875355230646222780590969416782804080929)
def q11EdgeS000G024082P03LogP4 : Rat := ((7198971880487213599731565262558273473920571913450675227324092004949053428782508703753660801 : Rat) / 228166259637506167753474441037630591420686501961464424101347597747537488866949194903048958686488961)
def q11EdgeS000G024082P03LogP5 : Rat := ((372896319166166595228821954463592445431236185159642431302410853012880442369827929982143035521241207678451149676001 : Rat) / 886776710669264048648626418143123889306818891929387620633791971902144336134323809955503908812712438757989755485750335086049)
def q11EdgeS000G024082P03LogP6 : Rat := ((19315489372110843044886259689193934883112015402763810424878090558734769524821390080968217525399444244360409162322195779353246151544731201 : Rat) / 3446490887104567223396632696378727030354709238846699725417971995250388325381814285120589273286757213296204281056287659174322950837964047096381503041)
theorem q11EdgeS000G024082P03LogH6_exact : hsum (q11EdgeS000G024082P03LogY ^ 2) 6 0 = q11EdgeS000G024082P03LogH6 := by
  have hBridge1 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt2 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge6 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge8 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082P03LogH5_exact : hsum (q11EdgeS000G024082P03LogY ^ 2) 5 1 = q11EdgeS000G024082P03LogH5 := by
  have hBridge1 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt2 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge6 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge8 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51798551981693479855201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3886537440189929481741409 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH6)) = q11EdgeS000G024082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P03LogY ^ 2) 5 0 q11EdgeS000G024082P03LogH6 q11EdgeS000G024082P03LogH5 q11EdgeS000G024082P03LogH6_exact hBridge32
theorem q11EdgeS000G024082P03LogH4_exact : hsum (q11EdgeS000G024082P03LogY ^ 2) 4 2 = q11EdgeS000G024082P03LogH4 := by
  have hBridge1 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt2 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge6 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge8 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P03LogH4 = N3.frac (43218098809924465617852308) (384767206578803018692399491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42751911842089224299155499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51798551981693479855201 : Int) * (1 : Int) * (42751911842089224299155499 : Int) = (51798551981693479855201 : Int) * 3886537440189929481741409 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH5) = N3.frac (51798551981693479855201) (42751911842089224299155499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42751911842089224299155499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384767206578803018692399491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42751911842089224299155499 + (51798551981693479855201 : Int) * 9) * (384767206578803018692399491 : Int) = (43218098809924465617852308 : Int) * 9 * 42751911842089224299155499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH5)) = N3.frac (43218098809924465617852308) (384767206578803018692399491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384767206578803018692399491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384767206578803018692399491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43218098809924465617852308 : Int) * 384767206578803018692399491 = (43218098809924465617852308 : Int) * 384767206578803018692399491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH5)) = q11EdgeS000G024082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P03LogY ^ 2) 4 1 q11EdgeS000G024082P03LogH5 q11EdgeS000G024082P03LogH4 q11EdgeS000G024082P03LogH5_exact hBridge32
theorem q11EdgeS000G024082P03LogH3_exact : hsum (q11EdgeS000G024082P03LogY ^ 2) 3 3 = q11EdgeS000G024082P03LogH3 := by
  have hBridge1 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt2 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge6 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge8 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P03LogH3 = N3.frac (1511082598690101741532895350916808204942874490800175) (10467885078880676150687425246086152788792051696559733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P03LogH4 = N3.frac (43218098809924465617852308) (384767206578803018692399491) := rfl
  have hInt19 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384767206578803018692399491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1495412154125810878669632178012307541256007385222819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51798551981693479855201 : Int) * (43218098809924465617852308 : Int) * (1495412154125810878669632178012307541256007385222819 : Int) = (2238634937755837551894738986357237669552443653908 : Int) * 3886537440189929481741409 * 384767206578803018692399491 := rfl
  have hBridge23 : ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH4) = N3.frac (2238634937755837551894738986357237669552443653908) (1495412154125810878669632178012307541256007385222819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1495412154125810878669632178012307541256007385222819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10467885078880676150687425246086152788792051696559733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1495412154125810878669632178012307541256007385222819 + (2238634937755837551894738986357237669552443653908 : Int) * 7) * (10467885078880676150687425246086152788792051696559733 : Int) = (1511082598690101741532895350916808204942874490800175 : Int) * 7 * 1495412154125810878669632178012307541256007385222819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH4)) = N3.frac (1511082598690101741532895350916808204942874490800175) (10467885078880676150687425246086152788792051696559733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10467885078880676150687425246086152788792051696559733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10467885078880676150687425246086152788792051696559733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1511082598690101741532895350916808204942874490800175 : Int) * 10467885078880676150687425246086152788792051696559733 = (1511082598690101741532895350916808204942874490800175 : Int) * 10467885078880676150687425246086152788792051696559733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH4)) = q11EdgeS000G024082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P03LogY ^ 2) 3 2 q11EdgeS000G024082P03LogH4 q11EdgeS000G024082P03LogH3 q11EdgeS000G024082P03LogH4_exact hBridge32
theorem q11EdgeS000G024082P03LogH2_exact : hsum (q11EdgeS000G024082P03LogY ^ 2) 2 4 = q11EdgeS000G024082P03LogH2 := by
  have hBridge1 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt2 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge6 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge8 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P03LogH2 = N3.frac (41075186731359669654675728391811468553651539136251550171320573315311355384672) (203419136393376305700610975233960149868105874189161934747709029152416140418985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P03LogH3 = N3.frac (1511082598690101741532895350916808204942874490800175) (10467885078880676150687425246086152788792051696559733) := rfl
  have hInt19 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10467885078880676150687425246086152788792051696559733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40683827278675261140122195046792029973621174837832386949541805830483228083797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51798551981693479855201 : Int) * (1511082598690101741532895350916808204942874490800175 : Int) * (40683827278675261140122195046792029973621174837832386949541805830483228083797 : Int) = (78271890536881702910706669003887716006072859683832644355753496965625460175 : Int) * 3886537440189929481741409 * 10467885078880676150687425246086152788792051696559733 := rfl
  have hBridge23 : ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH3) = N3.frac (78271890536881702910706669003887716006072859683832644355753496965625460175) (40683827278675261140122195046792029973621174837832386949541805830483228083797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40683827278675261140122195046792029973621174837832386949541805830483228083797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (203419136393376305700610975233960149868105874189161934747709029152416140418985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40683827278675261140122195046792029973621174837832386949541805830483228083797 + (78271890536881702910706669003887716006072859683832644355753496965625460175 : Int) * 5) * (203419136393376305700610975233960149868105874189161934747709029152416140418985 : Int) = (41075186731359669654675728391811468553651539136251550171320573315311355384672 : Int) * 5 * 40683827278675261140122195046792029973621174837832386949541805830483228083797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH3)) = N3.frac (41075186731359669654675728391811468553651539136251550171320573315311355384672) (203419136393376305700610975233960149868105874189161934747709029152416140418985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (203419136393376305700610975233960149868105874189161934747709029152416140418985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203419136393376305700610975233960149868105874189161934747709029152416140418985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41075186731359669654675728391811468553651539136251550171320573315311355384672 : Int) * 203419136393376305700610975233960149868105874189161934747709029152416140418985 = (41075186731359669654675728391811468553651539136251550171320573315311355384672 : Int) * 203419136393376305700610975233960149868105874189161934747709029152416140418985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH3)) = q11EdgeS000G024082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P03LogY ^ 2) 2 3 q11EdgeS000G024082P03LogH3 q11EdgeS000G024082P03LogH2 q11EdgeS000G024082P03LogH3_exact hBridge32
theorem q11EdgeS000G024082P03LogH1_exact : hsum (q11EdgeS000G024082P03LogY ^ 2) 1 5 = q11EdgeS000G024082P03LogH1 := by
  have hBridge1 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt2 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge6 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge8 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P03LogH1 = N3.frac (265659665076381723901224505775463592697318938524607869034357472080316395564344471378905172673109629027) (790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P03LogH2 = N3.frac (41075186731359669654675728391811468553651539136251550171320573315311355384672) (203419136393376305700610975233960149868105874189161934747709029152416140418985) := rfl
  have hInt19 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (203419136393376305700610975233960149868105874189161934747709029152416140418985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51798551981693479855201 : Int) * (41075186731359669654675728391811468553651539136251550171320573315311355384672 : Int) * (790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865 : Int) = (2127635195062100145961526377000259606426028759116459197300996681910595923018151265883625390214879072 : Int) * 3886537440189929481741409 * 203419136393376305700610975233960149868105874189161934747709029152416140418985 := rfl
  have hBridge23 : ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH2) = N3.frac (2127635195062100145961526377000259606426028759116459197300996681910595923018151265883625390214879072) (790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865 + (2127635195062100145961526377000259606426028759116459197300996681910595923018151265883625390214879072 : Int) * 3) * (790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865 : Int) = (265659665076381723901224505775463592697318938524607869034357472080316395564344471378905172673109629027 : Int) * 3 * 790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH2)) = N3.frac (265659665076381723901224505775463592697318938524607869034357472080316395564344471378905172673109629027) (790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (265659665076381723901224505775463592697318938524607869034357472080316395564344471378905172673109629027 : Int) * 790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865 = (265659665076381723901224505775463592697318938524607869034357472080316395564344471378905172673109629027 : Int) * 790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH2)) = q11EdgeS000G024082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P03LogY ^ 2) 1 4 q11EdgeS000G024082P03LogH2 q11EdgeS000G024082P03LogH1 q11EdgeS000G024082P03LogH2_exact hBridge32
theorem q11EdgeS000G024082P03LogH0_exact : hsum (q11EdgeS000G024082P03LogY ^ 2) 0 6 = q11EdgeS000G024082P03LogH0 := by
  have hBridge1 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt2 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge6 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge8 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P03LogH0 = N3.frac (3086442088439898167254456421892381685999924308852313133626415948519011401119430586640969458212316778184452446678255953859679212) (3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P03LogH1 = N3.frac (265659665076381723901224505775463592697318938524607869034357472080316395564344471378905172673109629027) (790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865) := rfl
  have hInt19 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51798551981693479855201 : Int) * (265659665076381723901224505775463592697318938524607869034357472080316395564344471378905172673109629027 : Int) * (3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785 : Int) = (13760785970898238686965883026457409551796848316985028130326765878081276413998585145148414176268177888017943920131042786519427 : Int) * 3886537440189929481741409 * 790596089643958871265788938195389999272678729296474229511169426195217398923978960339064641848684249865 := rfl
  have hBridge23 : ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH1) = N3.frac (13760785970898238686965883026457409551796848316985028130326765878081276413998585145148414176268177888017943920131042786519427) (3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785 + (13760785970898238686965883026457409551796848316985028130326765878081276413998585145148414176268177888017943920131042786519427 : Int) * 1) * (3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785 : Int) = (3086442088439898167254456421892381685999924308852313133626415948519011401119430586640969458212316778184452446678255953859679212 : Int) * 1 * 3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH1)) = N3.frac (3086442088439898167254456421892381685999924308852313133626415948519011401119430586640969458212316778184452446678255953859679212) (3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3086442088439898167254456421892381685999924308852313133626415948519011401119430586640969458212316778184452446678255953859679212 : Int) * 3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785 = (3086442088439898167254456421892381685999924308852313133626415948519011401119430586640969458212316778184452446678255953859679212 : Int) * 3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P03LogY ^ 2) * q11EdgeS000G024082P03LogH1)) = q11EdgeS000G024082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P03LogY ^ 2) 0 5 q11EdgeS000G024082P03LogH1 q11EdgeS000G024082P03LogH0 q11EdgeS000G024082P03LogH1_exact hBridge32
theorem q11EdgeS000G024082P03LogP0_exact : (q11EdgeS000G024082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P03LogP0 := by
  have hBridge1 : q11EdgeS000G024082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082P03LogP1_exact : (q11EdgeS000G024082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P03LogP1 := by
  have hBridge1 : q11EdgeS000G024082P03LogP1 = N3.frac (51798551981693479855201) (3886537440189929481741409) := rfl
  have hBridge2 : q11EdgeS000G024082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt4 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge8 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge10 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51798551981693479855201 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1 * 3886537440189929481741409 := rfl
  have hBridge15 : (q11EdgeS000G024082P03LogP0 * (q11EdgeS000G024082P03LogY ^ 2)) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51798551981693479855201 : Int) * 3886537440189929481741409 = (51798551981693479855201 : Int) * 3886537440189929481741409 := rfl
  have hBridge19 : (q11EdgeS000G024082P03LogP0 * (q11EdgeS000G024082P03LogY ^ 2)) = q11EdgeS000G024082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P03LogY ^ 2) 0 q11EdgeS000G024082P03LogP0 q11EdgeS000G024082P03LogP1 q11EdgeS000G024082P03LogP0_exact hBridge19
theorem q11EdgeS000G024082P03LogP2_exact : (q11EdgeS000G024082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P03LogP2 := by
  have hBridge1 : q11EdgeS000G024082P03LogP2 = N3.frac (2683089987400201529016291617715931599926750401) (15105173273998089683531638161740480214707145305281) := rfl
  have hBridge2 : q11EdgeS000G024082P03LogP1 = N3.frac (51798551981693479855201) (3886537440189929481741409) := rfl
  have hBridge3 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt4 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge8 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge10 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge9.trans hBridge8
  have hInt11 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15105173273998089683531638161740480214707145305281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51798551981693479855201 : Int) * (51798551981693479855201 : Int) * (15105173273998089683531638161740480214707145305281 : Int) = (2683089987400201529016291617715931599926750401 : Int) * 3886537440189929481741409 * 3886537440189929481741409 := rfl
  have hBridge15 : (q11EdgeS000G024082P03LogP1 * (q11EdgeS000G024082P03LogY ^ 2)) = N3.frac (2683089987400201529016291617715931599926750401) (15105173273998089683531638161740480214707145305281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15105173273998089683531638161740480214707145305281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15105173273998089683531638161740480214707145305281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2683089987400201529016291617715931599926750401 : Int) * 15105173273998089683531638161740480214707145305281 = (2683089987400201529016291617715931599926750401 : Int) * 15105173273998089683531638161740480214707145305281 := rfl
  have hBridge19 : (q11EdgeS000G024082P03LogP1 * (q11EdgeS000G024082P03LogY ^ 2)) = q11EdgeS000G024082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P03LogY ^ 2) 1 q11EdgeS000G024082P03LogP1 q11EdgeS000G024082P03LogP2 q11EdgeS000G024082P03LogP1_exact hBridge19
theorem q11EdgeS000G024082P03LogP3_exact : (q11EdgeS000G024082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P03LogP3 := by
  have hBridge1 : q11EdgeS000G024082P03LogP3 = N3.frac (138980176183910642806579605826893700181669910730879117511291948685601) (58706821469949871775068102520623419875355230646222780590969416782804080929) := rfl
  have hBridge2 : q11EdgeS000G024082P03LogP2 = N3.frac (2683089987400201529016291617715931599926750401) (15105173273998089683531638161740480214707145305281) := rfl
  have hBridge3 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt4 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge8 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge10 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge9.trans hBridge8
  have hInt11 : (15105173273998089683531638161740480214707145305281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58706821469949871775068102520623419875355230646222780590969416782804080929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2683089987400201529016291617715931599926750401 : Int) * (51798551981693479855201 : Int) * (58706821469949871775068102520623419875355230646222780590969416782804080929 : Int) = (138980176183910642806579605826893700181669910730879117511291948685601 : Int) * 15105173273998089683531638161740480214707145305281 * 3886537440189929481741409 := rfl
  have hBridge15 : (q11EdgeS000G024082P03LogP2 * (q11EdgeS000G024082P03LogY ^ 2)) = N3.frac (138980176183910642806579605826893700181669910730879117511291948685601) (58706821469949871775068102520623419875355230646222780590969416782804080929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58706821469949871775068102520623419875355230646222780590969416782804080929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58706821469949871775068102520623419875355230646222780590969416782804080929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138980176183910642806579605826893700181669910730879117511291948685601 : Int) * 58706821469949871775068102520623419875355230646222780590969416782804080929 = (138980176183910642806579605826893700181669910730879117511291948685601 : Int) * 58706821469949871775068102520623419875355230646222780590969416782804080929 := rfl
  have hBridge19 : (q11EdgeS000G024082P03LogP2 * (q11EdgeS000G024082P03LogY ^ 2)) = q11EdgeS000G024082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P03LogY ^ 2) 2 q11EdgeS000G024082P03LogP2 q11EdgeS000G024082P03LogP3 q11EdgeS000G024082P03LogP2_exact hBridge19
theorem q11EdgeS000G024082P03LogP4_exact : (q11EdgeS000G024082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P03LogP4 := by
  have hBridge1 : q11EdgeS000G024082P03LogP4 = N3.frac (7198971880487213599731565262558273473920571913450675227324092004949053428782508703753660801) (228166259637506167753474441037630591420686501961464424101347597747537488866949194903048958686488961) := rfl
  have hBridge2 : q11EdgeS000G024082P03LogP3 = N3.frac (138980176183910642806579605826893700181669910730879117511291948685601) (58706821469949871775068102520623419875355230646222780590969416782804080929) := rfl
  have hBridge3 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt4 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge8 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge10 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge9.trans hBridge8
  have hInt11 : (58706821469949871775068102520623419875355230646222780590969416782804080929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228166259637506167753474441037630591420686501961464424101347597747537488866949194903048958686488961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138980176183910642806579605826893700181669910730879117511291948685601 : Int) * (51798551981693479855201 : Int) * (228166259637506167753474441037630591420686501961464424101347597747537488866949194903048958686488961 : Int) = (7198971880487213599731565262558273473920571913450675227324092004949053428782508703753660801 : Int) * 58706821469949871775068102520623419875355230646222780590969416782804080929 * 3886537440189929481741409 := rfl
  have hBridge15 : (q11EdgeS000G024082P03LogP3 * (q11EdgeS000G024082P03LogY ^ 2)) = N3.frac (7198971880487213599731565262558273473920571913450675227324092004949053428782508703753660801) (228166259637506167753474441037630591420686501961464424101347597747537488866949194903048958686488961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228166259637506167753474441037630591420686501961464424101347597747537488866949194903048958686488961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228166259637506167753474441037630591420686501961464424101347597747537488866949194903048958686488961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7198971880487213599731565262558273473920571913450675227324092004949053428782508703753660801 : Int) * 228166259637506167753474441037630591420686501961464424101347597747537488866949194903048958686488961 = (7198971880487213599731565262558273473920571913450675227324092004949053428782508703753660801 : Int) * 228166259637506167753474441037630591420686501961464424101347597747537488866949194903048958686488961 := rfl
  have hBridge19 : (q11EdgeS000G024082P03LogP3 * (q11EdgeS000G024082P03LogY ^ 2)) = q11EdgeS000G024082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P03LogY ^ 2) 3 q11EdgeS000G024082P03LogP3 q11EdgeS000G024082P03LogP4 q11EdgeS000G024082P03LogP3_exact hBridge19
theorem q11EdgeS000G024082P03LogP5_exact : (q11EdgeS000G024082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P03LogP5 := by
  have hBridge1 : q11EdgeS000G024082P03LogP5 = N3.frac (372896319166166595228821954463592445431236185159642431302410853012880442369827929982143035521241207678451149676001) (886776710669264048648626418143123889306818891929387620633791971902144336134323809955503908812712438757989755485750335086049) := rfl
  have hBridge2 : q11EdgeS000G024082P03LogP4 = N3.frac (7198971880487213599731565262558273473920571913450675227324092004949053428782508703753660801) (228166259637506167753474441037630591420686501961464424101347597747537488866949194903048958686488961) := rfl
  have hBridge3 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt4 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge8 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge10 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge9.trans hBridge8
  have hInt11 : (228166259637506167753474441037630591420686501961464424101347597747537488866949194903048958686488961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (886776710669264048648626418143123889306818891929387620633791971902144336134323809955503908812712438757989755485750335086049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7198971880487213599731565262558273473920571913450675227324092004949053428782508703753660801 : Int) * (51798551981693479855201 : Int) * (886776710669264048648626418143123889306818891929387620633791971902144336134323809955503908812712438757989755485750335086049 : Int) = (372896319166166595228821954463592445431236185159642431302410853012880442369827929982143035521241207678451149676001 : Int) * 228166259637506167753474441037630591420686501961464424101347597747537488866949194903048958686488961 * 3886537440189929481741409 := rfl
  have hBridge15 : (q11EdgeS000G024082P03LogP4 * (q11EdgeS000G024082P03LogY ^ 2)) = N3.frac (372896319166166595228821954463592445431236185159642431302410853012880442369827929982143035521241207678451149676001) (886776710669264048648626418143123889306818891929387620633791971902144336134323809955503908812712438757989755485750335086049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (886776710669264048648626418143123889306818891929387620633791971902144336134323809955503908812712438757989755485750335086049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (886776710669264048648626418143123889306818891929387620633791971902144336134323809955503908812712438757989755485750335086049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (372896319166166595228821954463592445431236185159642431302410853012880442369827929982143035521241207678451149676001 : Int) * 886776710669264048648626418143123889306818891929387620633791971902144336134323809955503908812712438757989755485750335086049 = (372896319166166595228821954463592445431236185159642431302410853012880442369827929982143035521241207678451149676001 : Int) * 886776710669264048648626418143123889306818891929387620633791971902144336134323809955503908812712438757989755485750335086049 := rfl
  have hBridge19 : (q11EdgeS000G024082P03LogP4 * (q11EdgeS000G024082P03LogY ^ 2)) = q11EdgeS000G024082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P03LogY ^ 2) 4 q11EdgeS000G024082P03LogP4 q11EdgeS000G024082P03LogP5 q11EdgeS000G024082P03LogP4_exact hBridge19
theorem q11EdgeS000G024082P03LogP6_exact : (q11EdgeS000G024082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P03LogP6 := by
  have hBridge1 : q11EdgeS000G024082P03LogP6 = N3.frac (19315489372110843044886259689193934883112015402763810424878090558734769524821390080968217525399444244360409162322195779353246151544731201) (3446490887104567223396632696378727030354709238846699725417971995250388325381814285120589273286757213296204281056287659174322950837964047096381503041) := rfl
  have hBridge2 : q11EdgeS000G024082P03LogP5 = N3.frac (372896319166166595228821954463592445431236185159642431302410853012880442369827929982143035521241207678451149676001) (886776710669264048648626418143123889306818891929387620633791971902144336134323809955503908812712438757989755485750335086049) := rfl
  have hBridge3 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hInt4 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge8 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge10 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge9.trans hBridge8
  have hInt11 : (886776710669264048648626418143123889306818891929387620633791971902144336134323809955503908812712438757989755485750335086049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3446490887104567223396632696378727030354709238846699725417971995250388325381814285120589273286757213296204281056287659174322950837964047096381503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (372896319166166595228821954463592445431236185159642431302410853012880442369827929982143035521241207678451149676001 : Int) * (51798551981693479855201 : Int) * (3446490887104567223396632696378727030354709238846699725417971995250388325381814285120589273286757213296204281056287659174322950837964047096381503041 : Int) = (19315489372110843044886259689193934883112015402763810424878090558734769524821390080968217525399444244360409162322195779353246151544731201 : Int) * 886776710669264048648626418143123889306818891929387620633791971902144336134323809955503908812712438757989755485750335086049 * 3886537440189929481741409 := rfl
  have hBridge15 : (q11EdgeS000G024082P03LogP5 * (q11EdgeS000G024082P03LogY ^ 2)) = N3.frac (19315489372110843044886259689193934883112015402763810424878090558734769524821390080968217525399444244360409162322195779353246151544731201) (3446490887104567223396632696378727030354709238846699725417971995250388325381814285120589273286757213296204281056287659174322950837964047096381503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3446490887104567223396632696378727030354709238846699725417971995250388325381814285120589273286757213296204281056287659174322950837964047096381503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3446490887104567223396632696378727030354709238846699725417971995250388325381814285120589273286757213296204281056287659174322950837964047096381503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19315489372110843044886259689193934883112015402763810424878090558734769524821390080968217525399444244360409162322195779353246151544731201 : Int) * 3446490887104567223396632696378727030354709238846699725417971995250388325381814285120589273286757213296204281056287659174322950837964047096381503041 = (19315489372110843044886259689193934883112015402763810424878090558734769524821390080968217525399444244360409162322195779353246151544731201 : Int) * 3446490887104567223396632696378727030354709238846699725417971995250388325381814285120589273286757213296204281056287659174322950837964047096381503041 := rfl
  have hBridge19 : (q11EdgeS000G024082P03LogP5 * (q11EdgeS000G024082P03LogY ^ 2)) = q11EdgeS000G024082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P03LogY ^ 2) 5 q11EdgeS000G024082P03LogP5 q11EdgeS000G024082P03LogP6 q11EdgeS000G024082P03LogP5_exact hBridge19
def q11EdgeS000G024082P03LogPositive : QI := ⟨((79327642783 : Rat) / 68719476736), ((1269242284533 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G024082P03LogPositive_exact : logPos q11EdgeS000G024082P03LogArgument q11EdgeS000G024082P03LogK = q11EdgeS000G024082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082P03LogArgument q11EdgeS000G024082P03LogK q11EdgeS000G024082P03LogDown q11EdgeS000G024082P03LogUp q11EdgeS000G024082P03LogY q11EdgeS000G024082P03LogH0 q11EdgeS000G024082P03LogP6 q11EdgeS000G024082P03LogPositive
    q11EdgeS000G024082P03LogDown_exact q11EdgeS000G024082P03LogUp_exact q11EdgeS000G024082P03LogY_exact q11EdgeS000G024082P03LogH0_exact q11EdgeS000G024082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P03LogDown = N3.frac (871918675377) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082P03LogUp = N3.frac (435959337689) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G024082P03LogY = N3.frac (-227592952399) (1971430303153) := rfl
  have hBridge7 : q11EdgeS000G024082P03LogH0 = N3.frac (3086442088439898167254456421892381685999924308852313133626415948519011401119430586640969458212316778184452446678255953859679212) (3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785) := rfl
  have hBridge8 : q11EdgeS000G024082P03LogP6 = N3.frac (19315489372110843044886259689193934883112015402763810424878090558734769524821390080968217525399444244360409162322195779353246151544731201) (3446490887104567223396632696378727030354709238846699725417971995250388325381814285120589273286757213296204281056287659174322950837964047096381503041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (871918675377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871918675376 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971430303153 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971430303152 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227592952399 : Int) * 1 < (0 : Int) * 1971430303153 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227592952398 rfl
  have hBridge16 : q11EdgeS000G024082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G024082P03LogY) = N3.frac (227592952399) (1971430303153) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227592952399) (1971430303153))
  have hInt18 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227592952399 : Int) * (3086442088439898167254456421892381685999924308852313133626415948519011401119430586640969458212316778184452446678255953859679212 : Int) * (6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105 : Int) = (-702452467316571891752350840948372686562520137942227477342479411220261796361512860819362807206128632132843127338723392975124311222125829588 : Int) * 1971430303153 * 3072681302468999928567490538865924276448127460535328105496089182640930124705432001495821044036048600296434502758124911073159785 := rfl
  have hBridge22 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogH0) = N3.frac (-702452467316571891752350840948372686562520137942227477342479411220261796361512860819362807206128632132843127338723392975124311222125829588) (6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-702452467316571891752350840948372686562520137942227477342479411220261796361512860819362807206128632132843127338723392975124311222125829588 : Int) * (6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105 : Int) = (-1404904934633143783504701681896745373125040275884454954684958822440523592723025721638725614412257264265686254677446785950248622444251659176 : Int) * 1 * 6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogH0)) = N3.frac (-1404904934633143783504701681896745373125040275884454954684958822440523592723025721638725614412257264265686254677446785950248622444251659176) (6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3446490887104567223396632696378727030354709238846699725417971995250388325381814285120589273286757213296204281056287659174322950837964047096381503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6794516574378608859631691070981305634752419867860719123774314390230937332448442140588429288197711737708845488187013594982808236644012976748534155949460421388273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227592952399 : Int) * (19315489372110843044886259689193934883112015402763810424878090558734769524821390080968217525399444244360409162322195779353246151544731201 : Int) * (6794516574378608859631691070981305634752419867860719123774314390230937332448442140588429288197711737708845488187013594982808236644012976748534155949460421388273 : Int) = (4396069253230213499266558721811867756531618550546178719069139229912133714128910481674810287090113287367773126680558968311502058374649948548443101199 : Int) * 1971430303153 * 3446490887104567223396632696378727030354709238846699725417971995250388325381814285120589273286757213296204281056287659174322950837964047096381503041 := rfl
  have hBridge32 : ((-q11EdgeS000G024082P03LogY) * q11EdgeS000G024082P03LogP6) = N3.frac (4396069253230213499266558721811867756531618550546178719069139229912133714128910481674810287090113287367773126680558968311502058374649948548443101199) (6794516574378608859631691070981305634752419867860719123774314390230937332448442140588429288197711737708845488187013594982808236644012976748534155949460421388273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971430303153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227592952399 : Int) * (-227592952399 : Int) * (3886537440189929481741409 : Int) = (51798551981693479855201 : Int) * 1971430303153 * 1971430303153 := rfl
  have hBridge37 : (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) = N3.frac (51798551981693479855201) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G024082P03LogY ^ 2) = (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogY) := pow_two q11EdgeS000G024082P03LogY
  have hBridge39 : (q11EdgeS000G024082P03LogY ^ 2) = N3.frac (51798551981693479855201) (3886537440189929481741409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3886537440189929481741409 - (51798551981693479855201 : Int) * 1) * (3886537440189929481741409 : Int) = (3834738888208236001886208 : Int) * 1 * 3886537440189929481741409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G024082P03LogY ^ 2)) = N3.frac (3834738888208236001886208) (3886537440189929481741409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6794516574378608859631691070981305634752419867860719123774314390230937332448442140588429288197711737708845488187013594982808236644012976748534155949460421388273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3886537440189929481741409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6703961388590605956807590717641105813371738117975207446631598871672448565969465084910976555926035309200408209463635140211890116084553397174800650202243059941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3834738888208236001886208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4396069253230213499266558721811867756531618550546178719069139229912133714128910481674810287090113287367773126680558968311502058374649948548443101199 : Int) * 3886537440189929481741409 * (6703961388590605956807590717641105813371738117975207446631598871672448565969465084910976555926035309200408209463635140211890116084553397174800650202243059941376 : Int) = (4396069253230213499266558721811867756531618550546178719069139229912133714128910481674810287090113287367773126680558968311502058374649948548443101199 : Int) * 6794516574378608859631691070981305634752419867860719123774314390230937332448442140588429288197711737708845488187013594982808236644012976748534155949460421388273 * (3834738888208236001886208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G024082P03LogY) * q11EdgeS000G024082P03LogP6) / ((1 : Rat) - (q11EdgeS000G024082P03LogY ^ 2))) = N3.frac (4396069253230213499266558721811867756531618550546178719069139229912133714128910481674810287090113287367773126680558968311502058374649948548443101199) (6703961388590605956807590717641105813371738117975207446631598871672448565969465084910976555926035309200408209463635140211890116084553397174800650202243059941376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6703961388590605956807590717641105813371738117975207446631598871672448565969465084910976555926035309200408209463635140211890116084553397174800650202243059941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3351980694295302978403795358820552906685869058987603723315799435836224282984732542455488277963017654600204104731817570105945058042276698587400325101121529970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4396069253230213499266558721811867756531618550546178719069139229912133714128910481674810287090113287367773126680558968311502058374649948548443101199 : Int) * (3351980694295302978403795358820552906685869058987603723315799435836224282984732542455488277963017654600204104731817570105945058042276698587400325101121529970688 : Int) = (4396069253230213499266558721811867756531618550546178719069139229912133714128910481674810287090113287367773126680558968311502058374649948548443101199 : Int) * 1 * 6703961388590605956807590717641105813371738117975207446631598871672448565969465084910976555926035309200408209463635140211890116084553397174800650202243059941376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G024082P03LogY) * q11EdgeS000G024082P03LogP6) / ((1 : Rat) - (q11EdgeS000G024082P03LogY ^ 2)))) = N3.frac (4396069253230213499266558721811867756531618550546178719069139229912133714128910481674810287090113287367773126680558968311502058374649948548443101199) (3351980694295302978403795358820552906685869058987603723315799435836224282984732542455488277963017654600204104731817570105945058042276698587400325101121529970688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G024082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G024082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G024082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G024082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((435959337689 : Int) * 1099511627776 - (871918675377 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G024082P03LogUp - q11EdgeS000G024082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871918675377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (871918675377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (871918675377 : Int) = (1 : Int) * 1099511627776 * (871918675377 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G024082P03LogUp - q11EdgeS000G024082P03LogDown) / q11EdgeS000G024082P03LogDown) = N3.frac (1) (871918675377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3351980694295302978403795358820552906685869058987603723315799435836224282984732542455488277963017654600204104731817570105945058042276698587400325101121529970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1404904934633143783504701681896745373125040275884454954684958822440523592723025721638725614412257264265686254677446785950248622444251659176 : Int) * 3351980694295302978403795358820552906685869058987603723315799435836224282984732542455488277963017654600204104731817570105945058042276698587400325101121529970688 - (4396069253230213499266558721811867756531618550546178719069139229912133714128910481674810287090113287367773126680558968311502058374649948548443101199 : Int) * 6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105) * (3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640 : Int) = (-897907264517305171140671350967461710654517549263049051601747622375625853245980552640560776490076199638857082881846691207831841231262279690368883762490213373725613 : Int) * 6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105 * 3351980694295302978403795358820552906685869058987603723315799435836224282984732542455488277963017654600204104731817570105945058042276698587400325101121529970688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P03LogY) * q11EdgeS000G024082P03LogP6) / ((1 : Rat) - (q11EdgeS000G024082P03LogY ^ 2))))) = N3.frac (-897907264517305171140671350967461710654517549263049051601747622375625853245980552640560776490076199638857082881846691207831841231262279690368883762490213373725613) (3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G024082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (369218607131106847768438686317228184435098530114238958399748644675334839520203217176064392189720667940448354813122681948887495235331495940060365246943985664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-897907264517305171140671350967461710654517549263049051601747622375625853245980552640560776490076199638857082881846691207831841231262279690368883762490213373725613 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640) * (369218607131106847768438686317228184435098530114238958399748644675334839520203217176064392189720667940448354813122681948887495235331495940060365246943985664000000000000000000000 : Int) = (426214563417918967497748118347095663119686732638585167046359118829615685948238849854476815229595250450498732137900746107377459297725669958956844037414743597200874819338210567651 : Int) * 3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P03LogY) * q11EdgeS000G024082P03LogP6) / ((1 : Rat) - (q11EdgeS000G024082P03LogY ^ 2))))) + ((q11EdgeS000G024082P03LogK : Rat) * L2.lo)) = N3.frac (426214563417918967497748118347095663119686732638585167046359118829615685948238849854476815229595250450498732137900746107377459297725669958956844037414743597200874819338210567651) (369218607131106847768438686317228184435098530114238958399748644675334839520203217176064392189720667940448354813122681948887495235331495940060365246943985664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3351980694295302978403795358820552906685869058987603723315799435836224282984732542455488277963017654600204104731817570105945058042276698587400325101121529970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1404904934633143783504701681896745373125040275884454954684958822440523592723025721638725614412257264265686254677446785950248622444251659176 : Int) * 3351980694295302978403795358820552906685869058987603723315799435836224282984732542455488277963017654600204104731817570105945058042276698587400325101121529970688 + (4396069253230213499266558721811867756531618550546178719069139229912133714128910481674810287090113287367773126680558968311502058374649948548443101199 : Int) * 6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105) * (3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640 : Int) = (-897907264507150251165709557784155960007132134745461012749985949534576141624883523760922993277407387875678921188027135285199750014462709935523442381343309809955923 : Int) * 6057577031619015416560543218056908425139674097602345930684476262789732860893919905534734030306624254742641197437459008070800561504158302105 * 3351980694295302978403795358820552906685869058987603723315799435836224282984732542455488277963017654600204104731817570105945058042276698587400325101121529970688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P03LogY) * q11EdgeS000G024082P03LogP6) / ((1 : Rat) - (q11EdgeS000G024082P03LogY ^ 2))))) = N3.frac (-897907264507150251165709557784155960007132134745461012749985949534576141624883523760922993277407387875678921188027135285199750014462709935523442381343309809955923) (3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871918675377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-897907264507150251165709557784155960007132134745461012749985949534576141624883523760922993277407387875678921188027135285199750014462709935523442381343309809955923 : Int) * 871918675377 + (1 : Int) * 3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640) * (3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640 : Int) = (-897907264502710000244100268543264678953171768946576018278510683352574049517180875549788545777543478832099149620875345744565097778515243104300181116183141198443603 : Int) * 3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640 * 871918675377 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P03LogY) * q11EdgeS000G024082P03LogP6) / ((1 : Rat) - (q11EdgeS000G024082P03LogY ^ 2))))) + ((q11EdgeS000G024082P03LogUp - q11EdgeS000G024082P03LogDown) / q11EdgeS000G024082P03LogDown)) = N3.frac (-897907264502710000244100268543264678953171768946576018278510683352574049517180875549788545777543478832099149620875345744565097778515243104300181116183141198443603) (3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G024082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (369218607131106847768438686317228184435098530114238958399748644675334839520203217176064392189720667940448354813122681948887495235331495940060365246943985664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-897907264502710000244100268543264678953171768946576018278510683352574049517180875549788545777543478832099149620875345744565097778515243104300181116183141198443603 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640) * (369218607131106847768438686317228184435098530114238958399748644675334839520203217176064392189720667940448354813122681948887495235331495940060365246943985664000000000000000000000 : Int) = (426214563419310871461248537756658649644407739756366664099284352341474928228212754825366279494105162271847886723077778220013378385581727619347071901716876332359690656338446195229 : Int) * 3871537701911074940056383639437738607222178763130682300429748348390839046847366086536088961047285391063235740965249293472366542038829586868447375491795367116144640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P03LogY) * q11EdgeS000G024082P03LogP6) / ((1 : Rat) - (q11EdgeS000G024082P03LogY ^ 2))))) + ((q11EdgeS000G024082P03LogUp - q11EdgeS000G024082P03LogDown) / q11EdgeS000G024082P03LogDown)) + ((q11EdgeS000G024082P03LogK : Rat) * L2.hi)) = N3.frac (426214563419310871461248537756658649644407739756366664099284352341474928228212754825366279494105162271847886723077778220013378385581727619347071901716876332359690656338446195229) (369218607131106847768438686317228184435098530114238958399748644675334839520203217176064392189720667940448354813122681948887495235331495940060365246943985664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (369218607131106847768438686317228184435098530114238958399748644675334839520203217176064392189720667940448354813122681948887495235331495940060365246943985664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269242284528 : Int) * 369218607131106847768438686317228184435098530114238958399748644675334839520203217176064392189720667940448354813122681948887495235331495940060365246943985664000000000000000000000 ≤ (426214563417918967497748118347095663119686732638585167046359118829615685948238849854476815229595250450498732137900746107377459297725669958956844037414743597200874819338210567651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141098645036434261282367381642700205670224143355063969918040287477917104574565891029840017553499764360496505707174174349674302918807758256363344754966543269765824312995978674176 rfl
  have hInt115 : (426214563417918967497748118347095663119686732638585167046359118829615685948238849854476815229595250450498732137900746107377459297725669958956844037414743597200874819338210567651 : Int) * 1099511627776 < ((1269242284528 : Int)+1) * 369218607131106847768438686317228184435098530114238958399748644675334839520203217176064392189720667940448354813122681948887495235331495940060365246943985664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228119962094672586486071304674527978764874386759174988481708357197417734945637326146224374636220903579951849105948507599213192316523737683697020491977442394234175687004021325823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P03LogY) * q11EdgeS000G024082P03LogP6) / ((1 : Rat) - (q11EdgeS000G024082P03LogY ^ 2))))) + ((q11EdgeS000G024082P03LogK : Rat) * L2.lo))) = N3.frac (1269242284528) 1099511627776 := root129_rdn_cert (1269242284528 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (369218607131106847768438686317228184435098530114238958399748644675334839520203217176064392189720667940448354813122681948887495235331495940060365246943985664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269242284533 : Int)-1) * 369218607131106847768438686317228184435098530114238958399748644675334839520203217176064392189720667940448354813122681948887495235331495940060365246943985664000000000000000000000 < (426214563419310871461248537756658649644407739756366664099284352341474928228212754825366279494105162271847886723077778220013378385581727619347071901716876332359690656338446195229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194638809128219106075916770969735268263846001454078457368306188220647527839565770365458222372450958988155705747627020888567434135255412938511889670075307430502788086831675080703 rfl
  have hInt119 : (426214563419310871461248537756658649644407739756366664099284352341474928228212754825366279494105162271847886723077778220013378385581727619347071901716876332359690656338446195229 : Int) * 1099511627776 ≤ (1269242284533 : Int) * 369218607131106847768438686317228184435098530114238958399748644675334839520203217176064392189720667940448354813122681948887495235331495940060365246943985664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174579798002887741692521915347492916171252528660160501031442456454687311680637446810606169817269708952292649065495661060320061100076083001548475576868678233497211913168324919296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P03LogY) * q11EdgeS000G024082P03LogP6) / ((1 : Rat) - (q11EdgeS000G024082P03LogY ^ 2))))) + ((q11EdgeS000G024082P03LogUp - q11EdgeS000G024082P03LogDown) / q11EdgeS000G024082P03LogDown)) + ((q11EdgeS000G024082P03LogK : Rat) * L2.hi))) = N3.frac (1269242284533) 1099511627776 := root129_rup_cert (1269242284533 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G024082P03LogPositive.lo = N3.frac (79327642783) (68719476736) := rfl
  have hBridge122 : q11EdgeS000G024082P03LogPositive.hi = N3.frac (1269242284533) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269242284528 : Int) * 68719476736 = (79327642783 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P03LogY) * q11EdgeS000G024082P03LogP6) / ((1 : Rat) - (q11EdgeS000G024082P03LogY ^ 2))))) + ((q11EdgeS000G024082P03LogK : Rat) * L2.lo))) = q11EdgeS000G024082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269242284533 : Int) * 1099511627776 = (1269242284533 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G024082P03LogY * q11EdgeS000G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P03LogY) * q11EdgeS000G024082P03LogP6) / ((1 : Rat) - (q11EdgeS000G024082P03LogY ^ 2))))) + ((q11EdgeS000G024082P03LogUp - q11EdgeS000G024082P03LogDown) / q11EdgeS000G024082P03LogDown)) + ((q11EdgeS000G024082P03LogK : Rat) * L2.hi))) = q11EdgeS000G024082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G024082P03LogValue : QI := ⟨((79327642783 : Rat) / 68719476736), ((1269242284533 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G024082P03LogValue_exact : logI q11EdgeS000G024082P03LogArgument = q11EdgeS000G024082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082P03LogArgument q11EdgeS000G024082P03LogK q11EdgeS000G024082P03LogPositive q11EdgeS000G024082P03LogValue q11EdgeS000G024082P03LogK_exact q11EdgeS000G024082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P03LogArgument = N3.frac (4959785533127531933802745983128586279547201) (1563603928596953261779977471655815376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563603928596953261779977471655815376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563603928596953261779977471655815376562499 rfl
  have hInt7 : (0 : Int) * 1563603928596953261779977471655815376562500 < (4959785533127531933802745983128586279547201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4959785533127531933802745983128586279547200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P03LogPositive.lo = N3.frac (79327642783) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G024082P03LogPositive.hi = N3.frac (1269242284533) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G024082P03LogValue.lo = N3.frac (79327642783) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G024082P03LogValue.hi = N3.frac (1269242284533) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79327642783 : Int) * 68719476736 = (79327642783 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G024082P03LogPositive.lo = q11EdgeS000G024082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269242284533 : Int) * 1099511627776 = (1269242284533 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G024082P03LogPositive.hi = q11EdgeS000G024082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082P03AtanMagnitude : Rat := ((2226407754260360706399 : Rat) / 53796327912500000000)
def q11EdgeS000G024082P03AtanReduced : Rat := ((53796327912500000000 : Rat) / 2226407754260360706399)
def q11EdgeS000G024082P03AtanRatio : Rat := ((53796327912500000000 : Rat) / 2226407754260360706399)
def q11EdgeS000G024082P03AtanDown : Rat := ((26567320365 : Rat) / 1099511627776)
def q11EdgeS000G024082P03AtanUp : Rat := ((13283660183 : Rat) / 549755813888)
def q11EdgeS000G024082P03AtanIndex : Nat := 0
theorem q11EdgeS000G024082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082P03AtanArgument = q11EdgeS000G024082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082P03AtanArgument = N3.frac (2226407754260360706399) (53796327912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53796327912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53796327912499999999 rfl
  have hInt5 : (0 : Int) * 53796327912500000000 ≤ (2226407754260360706399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226407754260360706399 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082P03AtanMagnitude = N3.frac (2226407754260360706399) (53796327912500000000) := rfl
  have hInt8 : (53796327912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53796327912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226407754260360706399 : Int) * 53796327912500000000 = (2226407754260360706399 : Int) * 53796327912500000000 := rfl
  have hBridge11 : q11EdgeS000G024082P03AtanArgument = q11EdgeS000G024082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082P03AtanMagnitude = q11EdgeS000G024082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G024082P03AtanMagnitude = N3.frac (2226407754260360706399) (53796327912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53796327912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53796327912499999999 rfl
  have hInt5 : (1 : Int) * 53796327912500000000 < (2226407754260360706399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2172611426347860706398 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53796327912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2226407754260360706399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226407754260360706399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53796327912500000000 * (2226407754260360706399 : Int) = (53796327912500000000 : Int) * 1 * (2226407754260360706399 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082P03AtanMagnitude) = N3.frac (53796327912500000000) (2226407754260360706399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082P03AtanReduced = N3.frac (53796327912500000000) (2226407754260360706399) := rfl
  have hInt14 : (2226407754260360706399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2226407754260360706399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53796327912500000000 : Int) * 2226407754260360706399 = (53796327912500000000 : Int) * 2226407754260360706399 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082P03AtanMagnitude) = q11EdgeS000G024082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082P03AtanIndex_exact : atIdx q11EdgeS000G024082P03AtanReduced = q11EdgeS000G024082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G024082P03AtanReduced = N3.frac (53796327912500000000) (2226407754260360706399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2226407754260360706399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226407754260360706398 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53796327912500000000 : Int) * 8 < (1 : Int) * 2226407754260360706399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1796037130960360706398 rfl
  have hBridge13 : q11EdgeS000G024082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082P03AtanIndex]
theorem q11EdgeS000G024082P03AtanRatio_exact : (q11EdgeS000G024082P03AtanReduced - (q11EdgeS000G024082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082P03AtanReduced * ((q11EdgeS000G024082P03AtanIndex : Rat) / 4)) = q11EdgeS000G024082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G024082P03AtanReduced = N3.frac (53796327912500000000) (2226407754260360706399) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2226407754260360706399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2226407754260360706399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53796327912500000000 : Int) * 1 - (0 : Int) * 2226407754260360706399) * (2226407754260360706399 : Int) = (53796327912500000000 : Int) * 2226407754260360706399 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082P03AtanReduced - ((q11EdgeS000G024082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (53796327912500000000) (2226407754260360706399) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2226407754260360706399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53796327912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2226407754260360706399 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082P03AtanReduced * ((q11EdgeS000G024082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082P03AtanReduced * ((q11EdgeS000G024082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2226407754260360706399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2226407754260360706399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53796327912500000000 : Int) * 1 * (2226407754260360706399 : Int) = (53796327912500000000 : Int) * 2226407754260360706399 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P03AtanReduced - ((q11EdgeS000G024082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P03AtanReduced * ((q11EdgeS000G024082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53796327912500000000) (2226407754260360706399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082P03AtanRatio = N3.frac (53796327912500000000) (2226407754260360706399) := rfl
  have hInt35 : (2226407754260360706399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2226407754260360706399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53796327912500000000 : Int) * 2226407754260360706399 = (53796327912500000000 : Int) * 2226407754260360706399 := rfl
  have hBridge38 : ((q11EdgeS000G024082P03AtanReduced - ((q11EdgeS000G024082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P03AtanReduced * ((q11EdgeS000G024082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082P03AtanDown_exact : rdn q11EdgeS000G024082P03AtanRatio = q11EdgeS000G024082P03AtanDown := by
  have hBridge1 : q11EdgeS000G024082P03AtanRatio = N3.frac (53796327912500000000) (2226407754260360706399) := rfl
  have hInt2 : 0 < (2226407754260360706399 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26567320365 : Int) * 2226407754260360706399 ≤ (53796327912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 889142590240061484365 rfl
  have hInt4 : (53796327912500000000 : Int) * 1099511627776 < ((26567320365 : Int)+1) * 2226407754260360706399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1337265164020299222033 rfl
  have hBridge5 : (rdn q11EdgeS000G024082P03AtanRatio) = N3.frac (26567320365) 1099511627776 := root129_rdn_cert (26567320365 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26567320365 : Int) * 1099511627776 = (26567320365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082P03AtanRatio) = q11EdgeS000G024082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082P03AtanUp_exact : rup q11EdgeS000G024082P03AtanRatio = q11EdgeS000G024082P03AtanUp := by
  have hBridge1 : q11EdgeS000G024082P03AtanRatio = N3.frac (53796327912500000000) (2226407754260360706399) := rfl
  have hInt2 : 0 < (2226407754260360706399 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26567320366 : Int)-1) * 2226407754260360706399 < (53796327912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 889142590240061484364 rfl
  have hInt4 : (53796327912500000000 : Int) * 1099511627776 ≤ (26567320366 : Int) * 2226407754260360706399 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1337265164020299222034 rfl
  have hBridge5 : (rup q11EdgeS000G024082P03AtanRatio) = N3.frac (26567320366) 1099511627776 := root129_rup_cert (26567320366 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P03AtanUp = N3.frac (13283660183) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26567320366 : Int) * 549755813888 = (13283660183 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082P03AtanRatio) = q11EdgeS000G024082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082P03AtanH0 : Rat := ((198794558383885141434020470092355591054688571592907989192044517139253870540742639684611897156663843220326378727147557386177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G024082P03AtanH1 : Rat := ((164413410666284443584969021484983026066155919070645866885602881967259543074598771249119343722898357 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G024082P03AtanH2 : Rat := ((135990513897784835541785379650656581876147815814370874772033856201169557877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G024082P03AtanH3 : Rat := ((16069221153107714784540589800074155347852840264311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G024082P03AtanH4 : Rat := ((13291831613158532028168911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G024082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P03AtanP1 : Rat := ((705822511376543733225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G024082P03AtanP2 : Rat := ((498185417565891207714152438981019968900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G024082P03AtanP3 : Rat := ((351630482557529437150141812495248673831233320977489736535765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G024082P03AtanP4 : Rat := ((248188710275301383903650158198834997448109981058343738605281226329283242171125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G024082P03AtanP5 : Rat := ((175177178781818627580009237332538309446054750819657295571600020898630158482479290052340668260523916015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G024082P03AtanP6 : Rat := ((123643996263641013739425217081069757182088399071157558141196793827961147076089701173806564529116953454010494965294804931640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G024082P03AtanH6_exact : hsum (-q11EdgeS000G024082P03AtanDown ^ 2) 6 0 = q11EdgeS000G024082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26567320365 : Int) * (26567320365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03AtanDown ^ 2) = (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) := pow_two q11EdgeS000G024082P03AtanDown
  have hBridge8 : (q11EdgeS000G024082P03AtanDown ^ 2) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P03AtanDown ^ 2)) = N3.frac (-705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082P03AtanH5_exact : hsum (-q11EdgeS000G024082P03AtanDown ^ 2) 5 1 = q11EdgeS000G024082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26567320365 : Int) * (26567320365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03AtanDown ^ 2) = (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) := pow_two q11EdgeS000G024082P03AtanDown
  have hBridge8 : (q11EdgeS000G024082P03AtanDown ^ 2) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P03AtanDown ^ 2)) = N3.frac (-705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-705822511376543733225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH6)) = q11EdgeS000G024082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P03AtanDown ^ 2) 5 0 q11EdgeS000G024082P03AtanH6 q11EdgeS000G024082P03AtanH5 q11EdgeS000G024082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7cff093f84fce271 : q11EdgeS000G024082P03AtanH4 = N3.frac (13291831613158532028168911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanH4_exact : hsum (-q11EdgeS000G024082P03AtanDown ^ 2) 4 2 = q11EdgeS000G024082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26567320365 : Int) * (26567320365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03AtanDown ^ 2) = (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) := pow_two q11EdgeS000G024082P03AtanDown
  have hBridge8 : (q11EdgeS000G024082P03AtanDown ^ 2) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P03AtanDown ^ 2)) = N3.frac (-705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P03AtanH4 = N3.frac (13291831613158532028168911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cff093f84fce271
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-705822511376543733225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-705822511376543733225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH5) = N3.frac (-705822511376543733225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-705822511376543733225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291831613158532028168911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH5)) = N3.frac (13291831613158532028168911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291831613158532028168911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291831613158532028168911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH5)) = q11EdgeS000G024082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P03AtanDown ^ 2) 4 1 q11EdgeS000G024082P03AtanH5 q11EdgeS000G024082P03AtanH4 q11EdgeS000G024082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c260ed5f9ca5fa54 : q11EdgeS000G024082P03AtanH3 = N3.frac (16069221153107714784540589800074155347852840264311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanH3_exact : hsum (-q11EdgeS000G024082P03AtanDown ^ 2) 3 3 = q11EdgeS000G024082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26567320365 : Int) * (26567320365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03AtanDown ^ 2) = (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) := pow_two q11EdgeS000G024082P03AtanDown
  have hBridge8 : (q11EdgeS000G024082P03AtanDown ^ 2) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P03AtanDown ^ 2)) = N3.frac (-705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P03AtanH3 = N3.frac (16069221153107714784540589800074155347852840264311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c260ed5f9ca5fa54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P03AtanH4 = N3.frac (13291831613158532028168911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cff093f84fce271
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-705822511376543733225 : Int) * (13291831613158532028168911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1042408218888187957134765686422552623202529775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH4) = N3.frac (-1042408218888187957134765686422552623202529775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1042408218888187957134765686422552623202529775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16069221153107714784540589800074155347852840264311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH4)) = N3.frac (16069221153107714784540589800074155347852840264311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16069221153107714784540589800074155347852840264311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16069221153107714784540589800074155347852840264311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH4)) = q11EdgeS000G024082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P03AtanDown ^ 2) 3 2 q11EdgeS000G024082P03AtanH4 q11EdgeS000G024082P03AtanH3 q11EdgeS000G024082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e9a49094fc3f24f9 : q11EdgeS000G024082P03AtanH2 = N3.frac (135990513897784835541785379650656581876147815814370874772033856201169557877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanH2_exact : hsum (-q11EdgeS000G024082P03AtanDown ^ 2) 2 4 = q11EdgeS000G024082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26567320365 : Int) * (26567320365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03AtanDown ^ 2) = (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) := pow_two q11EdgeS000G024082P03AtanDown
  have hBridge8 : (q11EdgeS000G024082P03AtanDown ^ 2) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P03AtanDown ^ 2)) = N3.frac (-705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P03AtanH2 = N3.frac (135990513897784835541785379650656581876147815814370874772033856201169557877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e9a49094fc3f24f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P03AtanH3 = N3.frac (16069221153107714784540589800074155347852840264311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c260ed5f9ca5fa54
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-705822511376543733225 : Int) * (16069221153107714784540589800074155347852840264311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-11342018030151567225705581309628768513688849010357000665964259672432975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH3) = N3.frac (-11342018030151567225705581309628768513688849010357000665964259672432975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-11342018030151567225705581309628768513688849010357000665964259672432975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135990513897784835541785379650656581876147815814370874772033856201169557877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH3)) = N3.frac (135990513897784835541785379650656581876147815814370874772033856201169557877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135990513897784835541785379650656581876147815814370874772033856201169557877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135990513897784835541785379650656581876147815814370874772033856201169557877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH3)) = q11EdgeS000G024082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P03AtanDown ^ 2) 2 3 q11EdgeS000G024082P03AtanH3 q11EdgeS000G024082P03AtanH2 q11EdgeS000G024082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_57e894e64f5156ff : q11EdgeS000G024082P03AtanH1 = N3.frac (164413410666284443584969021484983026066155919070645866885602881967259543074598771249119343722898357) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanH1_exact : hsum (-q11EdgeS000G024082P03AtanDown ^ 2) 1 5 = q11EdgeS000G024082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26567320365 : Int) * (26567320365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03AtanDown ^ 2) = (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) := pow_two q11EdgeS000G024082P03AtanDown
  have hBridge8 : (q11EdgeS000G024082P03AtanDown ^ 2) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P03AtanDown ^ 2)) = N3.frac (-705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P03AtanH1 = N3.frac (164413410666284443584969021484983026066155919070645866885602881967259543074598771249119343722898357) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57e894e64f5156ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P03AtanH2 = N3.frac (135990513897784835541785379650656581876147815814370874772033856201169557877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e9a49094fc3f24f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-705822511376543733225 : Int) * (135990513897784835541785379650656581876147815814370874772033856201169557877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-19197033208544253149216630024162252750776383605465466773107278350458603503517034216245657072665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH2) = N3.frac (-19197033208544253149216630024162252750776383605465466773107278350458603503517034216245657072665) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-19197033208544253149216630024162252750776383605465466773107278350458603503517034216245657072665 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164413410666284443584969021484983026066155919070645866885602881967259543074598771249119343722898357 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH2)) = N3.frac (164413410666284443584969021484983026066155919070645866885602881967259543074598771249119343722898357) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164413410666284443584969021484983026066155919070645866885602881967259543074598771249119343722898357 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164413410666284443584969021484983026066155919070645866885602881967259543074598771249119343722898357 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH2)) = q11EdgeS000G024082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P03AtanDown ^ 2) 1 4 q11EdgeS000G024082P03AtanH2 q11EdgeS000G024082P03AtanH1 q11EdgeS000G024082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_009e3b9063fe75b1 : q11EdgeS000G024082P03AtanH0 = N3.frac (198794558383885141434020470092355591054688571592907989192044517139253870540742639684611897156663843220326378727147557386177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanH0_exact : hsum (-q11EdgeS000G024082P03AtanDown ^ 2) 0 6 = q11EdgeS000G024082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26567320365 : Int) * (26567320365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P03AtanDown ^ 2) = (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) := pow_two q11EdgeS000G024082P03AtanDown
  have hBridge8 : (q11EdgeS000G024082P03AtanDown ^ 2) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P03AtanDown ^ 2)) = N3.frac (-705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P03AtanH0 = N3.frac (198794558383885141434020470092355591054688571592907989192044517139253870540742639684611897156663843220326378727147557386177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_009e3b9063fe75b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P03AtanH1 = N3.frac (164413410666284443584969021484983026066155919070645866885602881967259543074598771249119343722898357) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57e894e64f5156ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-705822511376543733225 : Int) * (164413410666284443584969021484983026066155919070645866885602881967259543074598771249119343722898357 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-38682228806819969485306151876323268698774454942221295916253314375996354554132301870795045906769800238165514753999603775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH1) = N3.frac (-38682228806819969485306151876323268698774454942221295916253314375996354554132301870795045906769800238165514753999603775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-38682228806819969485306151876323268698774454942221295916253314375996354554132301870795045906769800238165514753999603775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198794558383885141434020470092355591054688571592907989192044517139253870540742639684611897156663843220326378727147557386177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH1)) = N3.frac (198794558383885141434020470092355591054688571592907989192044517139253870540742639684611897156663843220326378727147557386177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198794558383885141434020470092355591054688571592907989192044517139253870540742639684611897156663843220326378727147557386177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198794558383885141434020470092355591054688571592907989192044517139253870540742639684611897156663843220326378727147557386177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P03AtanDown ^ 2)) * q11EdgeS000G024082P03AtanH1)) = q11EdgeS000G024082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P03AtanDown ^ 2) 0 5 q11EdgeS000G024082P03AtanH1 q11EdgeS000G024082P03AtanH0 q11EdgeS000G024082P03AtanH1_exact hBridge33
theorem q11EdgeS000G024082P03AtanP0_exact : (q11EdgeS000G024082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G024082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6e756879af312005 : q11EdgeS000G024082P03AtanP1 = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanP1_exact : (q11EdgeS000G024082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G024082P03AtanP1 = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e756879af312005
  have hBridge2 : q11EdgeS000G024082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26567320365 : Int) * (26567320365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P03AtanDown ^ 2) = (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) := pow_two q11EdgeS000G024082P03AtanDown
  have hBridge10 : (q11EdgeS000G024082P03AtanDown ^ 2) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (705822511376543733225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P03AtanP0 * (q11EdgeS000G024082P03AtanDown ^ 2)) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (705822511376543733225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (705822511376543733225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P03AtanP0 * (q11EdgeS000G024082P03AtanDown ^ 2)) = q11EdgeS000G024082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P03AtanDown ^ 2) 0 q11EdgeS000G024082P03AtanP0 q11EdgeS000G024082P03AtanP1 q11EdgeS000G024082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b159442640c8b305 : q11EdgeS000G024082P03AtanP2 = N3.frac (498185417565891207714152438981019968900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanP2_exact : (q11EdgeS000G024082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G024082P03AtanP2 = N3.frac (498185417565891207714152438981019968900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b159442640c8b305
  have hBridge2 : q11EdgeS000G024082P03AtanP1 = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e756879af312005
  have hBridge3 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26567320365 : Int) * (26567320365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P03AtanDown ^ 2) = (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) := pow_two q11EdgeS000G024082P03AtanDown
  have hBridge10 : (q11EdgeS000G024082P03AtanDown ^ 2) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (705822511376543733225 : Int) * (705822511376543733225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (498185417565891207714152438981019968900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P03AtanP1 * (q11EdgeS000G024082P03AtanDown ^ 2)) = N3.frac (498185417565891207714152438981019968900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (498185417565891207714152438981019968900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (498185417565891207714152438981019968900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P03AtanP1 * (q11EdgeS000G024082P03AtanDown ^ 2)) = q11EdgeS000G024082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P03AtanDown ^ 2) 1 q11EdgeS000G024082P03AtanP1 q11EdgeS000G024082P03AtanP2 q11EdgeS000G024082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a796e2dbc76e65fa : q11EdgeS000G024082P03AtanP3 = N3.frac (351630482557529437150141812495248673831233320977489736535765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanP3_exact : (q11EdgeS000G024082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G024082P03AtanP3 = N3.frac (351630482557529437150141812495248673831233320977489736535765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a796e2dbc76e65fa
  have hBridge2 : q11EdgeS000G024082P03AtanP2 = N3.frac (498185417565891207714152438981019968900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b159442640c8b305
  have hBridge3 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26567320365 : Int) * (26567320365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P03AtanDown ^ 2) = (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) := pow_two q11EdgeS000G024082P03AtanDown
  have hBridge10 : (q11EdgeS000G024082P03AtanDown ^ 2) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (498185417565891207714152438981019968900625 : Int) * (705822511376543733225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (351630482557529437150141812495248673831233320977489736535765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P03AtanP2 * (q11EdgeS000G024082P03AtanDown ^ 2)) = N3.frac (351630482557529437150141812495248673831233320977489736535765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351630482557529437150141812495248673831233320977489736535765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (351630482557529437150141812495248673831233320977489736535765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P03AtanP2 * (q11EdgeS000G024082P03AtanDown ^ 2)) = q11EdgeS000G024082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P03AtanDown ^ 2) 2 q11EdgeS000G024082P03AtanP2 q11EdgeS000G024082P03AtanP3 q11EdgeS000G024082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fb2b9385da51fa4a : q11EdgeS000G024082P03AtanP4 = N3.frac (248188710275301383903650158198834997448109981058343738605281226329283242171125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanP4_exact : (q11EdgeS000G024082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G024082P03AtanP4 = N3.frac (248188710275301383903650158198834997448109981058343738605281226329283242171125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb2b9385da51fa4a
  have hBridge2 : q11EdgeS000G024082P03AtanP3 = N3.frac (351630482557529437150141812495248673831233320977489736535765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a796e2dbc76e65fa
  have hBridge3 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26567320365 : Int) * (26567320365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P03AtanDown ^ 2) = (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) := pow_two q11EdgeS000G024082P03AtanDown
  have hBridge10 : (q11EdgeS000G024082P03AtanDown ^ 2) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (351630482557529437150141812495248673831233320977489736535765625 : Int) * (705822511376543733225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (248188710275301383903650158198834997448109981058343738605281226329283242171125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P03AtanP3 * (q11EdgeS000G024082P03AtanDown ^ 2)) = N3.frac (248188710275301383903650158198834997448109981058343738605281226329283242171125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (248188710275301383903650158198834997448109981058343738605281226329283242171125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (248188710275301383903650158198834997448109981058343738605281226329283242171125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P03AtanP3 * (q11EdgeS000G024082P03AtanDown ^ 2)) = q11EdgeS000G024082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P03AtanDown ^ 2) 3 q11EdgeS000G024082P03AtanP3 q11EdgeS000G024082P03AtanP4 q11EdgeS000G024082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b222d743c065c3bf : q11EdgeS000G024082P03AtanP5 = N3.frac (175177178781818627580009237332538309446054750819657295571600020898630158482479290052340668260523916015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanP5_exact : (q11EdgeS000G024082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G024082P03AtanP5 = N3.frac (175177178781818627580009237332538309446054750819657295571600020898630158482479290052340668260523916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b222d743c065c3bf
  have hBridge2 : q11EdgeS000G024082P03AtanP4 = N3.frac (248188710275301383903650158198834997448109981058343738605281226329283242171125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb2b9385da51fa4a
  have hBridge3 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26567320365 : Int) * (26567320365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P03AtanDown ^ 2) = (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) := pow_two q11EdgeS000G024082P03AtanDown
  have hBridge10 : (q11EdgeS000G024082P03AtanDown ^ 2) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (248188710275301383903650158198834997448109981058343738605281226329283242171125390625 : Int) * (705822511376543733225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (175177178781818627580009237332538309446054750819657295571600020898630158482479290052340668260523916015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P03AtanP4 * (q11EdgeS000G024082P03AtanDown ^ 2)) = N3.frac (175177178781818627580009237332538309446054750819657295571600020898630158482479290052340668260523916015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175177178781818627580009237332538309446054750819657295571600020898630158482479290052340668260523916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (175177178781818627580009237332538309446054750819657295571600020898630158482479290052340668260523916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P03AtanP4 * (q11EdgeS000G024082P03AtanDown ^ 2)) = q11EdgeS000G024082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P03AtanDown ^ 2) 4 q11EdgeS000G024082P03AtanP4 q11EdgeS000G024082P03AtanP5 q11EdgeS000G024082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6c88871e918eb33f : q11EdgeS000G024082P03AtanP6 = N3.frac (123643996263641013739425217081069757182088399071157558141196793827961147076089701173806564529116953454010494965294804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanP6_exact : (q11EdgeS000G024082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G024082P03AtanP6 = N3.frac (123643996263641013739425217081069757182088399071157558141196793827961147076089701173806564529116953454010494965294804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6c88871e918eb33f
  have hBridge2 : q11EdgeS000G024082P03AtanP5 = N3.frac (175177178781818627580009237332538309446054750819657295571600020898630158482479290052340668260523916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b222d743c065c3bf
  have hBridge3 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26567320365 : Int) * (26567320365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705822511376543733225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P03AtanDown ^ 2) = (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanDown) := pow_two q11EdgeS000G024082P03AtanDown
  have hBridge10 : (q11EdgeS000G024082P03AtanDown ^ 2) = N3.frac (705822511376543733225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175177178781818627580009237332538309446054750819657295571600020898630158482479290052340668260523916015625 : Int) * (705822511376543733225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (123643996263641013739425217081069757182088399071157558141196793827961147076089701173806564529116953454010494965294804931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P03AtanP5 * (q11EdgeS000G024082P03AtanDown ^ 2)) = N3.frac (123643996263641013739425217081069757182088399071157558141196793827961147076089701173806564529116953454010494965294804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123643996263641013739425217081069757182088399071157558141196793827961147076089701173806564529116953454010494965294804931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (123643996263641013739425217081069757182088399071157558141196793827961147076089701173806564529116953454010494965294804931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P03AtanP5 * (q11EdgeS000G024082P03AtanDown ^ 2)) = q11EdgeS000G024082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P03AtanDown ^ 2) 5 q11EdgeS000G024082P03AtanP5 q11EdgeS000G024082P03AtanP6 q11EdgeS000G024082P03AtanP5_exact hBridge19
def q11EdgeS000G024082P03AtanSeries : QI := ⟨((83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615 : Rat) / (1001 * 2 ^ 520)), ((83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G024082P03AtanShifted : QI := ⟨((83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615 : Rat) / (1001 * 2 ^ 520)), ((83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G024082P03AtanPositive : QI := ⟨((506781367741501728169326308897380636839345651646232704515651867988668023994324798914302094407981011754056156078872449076357764083540400829302944444105998759142861751833062423 : Rat) / (95462799072265625 * 2 ^ 520)), ((506781367741799739025625836769058165389114475497171597894012966324873615505144043150542071783919535793370211792338099776423367103855863522836210838111979908679658942098576361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G024082P03AtanValue : QI := ⟨((1700546674381 : Rat) / 1099511627776), ((1700546674383 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d82b8082442aefc9 : q11EdgeS000G024082P03AtanSeries.lo = N3.frac (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c0fb1bbc18614c1 : q11EdgeS000G024082P03AtanSeries.hi = N3.frac (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanSeries_exact : atser q11EdgeS000G024082P03AtanRatio = q11EdgeS000G024082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082P03AtanRatio q11EdgeS000G024082P03AtanDown q11EdgeS000G024082P03AtanUp q11EdgeS000G024082P03AtanH0 q11EdgeS000G024082P03AtanP6 q11EdgeS000G024082P03AtanSeries
    q11EdgeS000G024082P03AtanDown_exact q11EdgeS000G024082P03AtanUp_exact q11EdgeS000G024082P03AtanH0_exact q11EdgeS000G024082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P03AtanDown = N3.frac (26567320365) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082P03AtanUp = N3.frac (13283660183) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G024082P03AtanH0 = N3.frac (198794558383885141434020470092355591054688571592907989192044517139253870540742639684611897156663843220326378727147557386177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_009e3b9063fe75b1
  have hBridge7 : q11EdgeS000G024082P03AtanP6 = N3.frac (123643996263641013739425217081069757182088399071157558141196793827961147076089701173806564529116953454010494965294804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6c88871e918eb33f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26567320365 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26567320365 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (26567320365 : Int) * (198794558383885141434020470092355591054688571592907989192044517139253870540742639684611897156663843220326378727147557386177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (5281438719403373205840957338911512125048839516813024910833004196180290895722145493516846832451520917446544183504450079705786381594605 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanH0) = N3.frac (5281438719403373205840957338911512125048839516813024910833004196180290895722145493516846832451520917446544183504450079705786381594605) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26567320365 : Int) * (123643996263641013739425217081069757182088399071157558141196793827961147076089701173806564529116953454010494965294804931640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3284889659945013813368676373152450415969302137873411278528289126138298489143358122561635546385095472965490113815206639289078409423828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanP6) = N3.frac (3284889659945013813368676373152450415969302137873411278528289126138298489143358122561635546385095472965490113815206639289078409423828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3284889659945013813368676373152450415969302137873411278528289126138298489143358122561635546385095472965490113815206639289078409423828125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3284889659945013813368676373152450415969302137873411278528289126138298489143358122561635546385095472965490113815206639289078409423828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanP6) / (13 : Rat)) = N3.frac (3284889659945013813368676373152450415969302137873411278528289126138298489143358122561635546385095472965490113815206639289078409423828125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((5281438719403373205840957338911512125048839516813024910833004196180290895722145493516846832451520917446544183504450079705786381594605 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3284889659945013813368676373152450415969302137873411278528289126138298489143358122561635546385095472965490113815206639289078409423828125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanH0) - ((q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanP6) / (13 : Rat))) = N3.frac (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((5281438719403373205840957338911512125048839516813024910833004196180290895722145493516846832451520917446544183504450079705786381594605 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3284889659945013813368676373152450415969302137873411278528289126138298489143358122561635546385095472965490113815206639289078409423828125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (83003279223789086053079888755386379600270411944496570082426019480037965730545515000413882980463506330064596370721398575993952504946850215050999649123517911865 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanH0) + ((q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanP6) / (13 : Rat))) = N3.frac (83003279223789086053079888755386379600270411944496570082426019480037965730545515000413882980463506330064596370721398575993952504946850215050999649123517911865) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13283660183 : Int) * 1099511627776 - (26567320365 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G024082P03AtanUp - q11EdgeS000G024082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((83003279223789086053079888755386379600270411944496570082426019480037965730545515000413882980463506330064596370721398575993952504946850215050999649123517911865 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanH0) + ((q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P03AtanUp - q11EdgeS000G024082P03AtanDown)) = N3.frac (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082P03AtanSeries.lo = N3.frac (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d82b8082442aefc9
  have hBridge52 : q11EdgeS000G024082P03AtanSeries.hi = N3.frac (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c0fb1bbc18614c1
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanH0) - ((q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanP6) / (13 : Rat))) = q11EdgeS000G024082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanH0) + ((q11EdgeS000G024082P03AtanDown * q11EdgeS000G024082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P03AtanUp - q11EdgeS000G024082P03AtanDown)) = q11EdgeS000G024082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a3ef4e7850a75ab5 : q11EdgeS000G024082P03AtanShifted.lo = N3.frac (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ceb363ebe6d4d93 : q11EdgeS000G024082P03AtanShifted.hi = N3.frac (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanShifted_exact : atanS q11EdgeS000G024082P03AtanReduced = q11EdgeS000G024082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082P03AtanReduced q11EdgeS000G024082P03AtanRatio q11EdgeS000G024082P03AtanIndex q11EdgeS000G024082P03AtanSeries q11EdgeS000G024082P03AtanShifted
    q11EdgeS000G024082P03AtanIndex_exact q11EdgeS000G024082P03AtanRatio_exact q11EdgeS000G024082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P03AtanSeries.lo = N3.frac (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d82b8082442aefc9
  have hBridge5 : q11EdgeS000G024082P03AtanSeries.hi = N3.frac (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c0fb1bbc18614c1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082P03AtanSeries.lo) = N3.frac (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082P03AtanSeries.hi) = N3.frac (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082P03AtanShifted.lo = N3.frac (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3ef4e7850a75ab5
  have hBridge17 : q11EdgeS000G024082P03AtanShifted.hi = N3.frac (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ceb363ebe6d4d93
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082P03AtanSeries.lo) = q11EdgeS000G024082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082P03AtanSeries.hi) = q11EdgeS000G024082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f05094a89bc4e17a : q11EdgeS000G024082P03AtanPositive.lo = N3.frac (506781367741501728169326308897380636839345651646232704515651867988668023994324798914302094407981011754056156078872449076357764083540400829302944444105998759142861751833062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1e1f66af2c6b506 : q11EdgeS000G024082P03AtanPositive.hi = N3.frac (506781367741799739025625836769058165389114475497171597894012966324873615505144043150542071783919535793370211792338099776423367103855863522836210838111979908679658942098576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P03AtanPositive_exact : atanP q11EdgeS000G024082P03AtanMagnitude = q11EdgeS000G024082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082P03AtanMagnitude q11EdgeS000G024082P03AtanReduced q11EdgeS000G024082P03AtanShifted q11EdgeS000G024082P03AtanPositive
    q11EdgeS000G024082P03AtanReduced_exact q11EdgeS000G024082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P03AtanMagnitude = N3.frac (2226407754260360706399) (53796327912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53796327912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53796327912499999999 rfl
  have hInt7 : (1 : Int) * 53796327912500000000 < (2226407754260360706399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2172611426347860706398 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082P03AtanShifted.lo = N3.frac (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3ef4e7850a75ab5
  have hBridge24 : q11EdgeS000G024082P03AtanShifted.hi = N3.frac (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ceb363ebe6d4d93
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (83003279226913956351946196978999358427293371416550916823233655602047981847130512110972468366203932739231151833852385334046480534465193638705967222715114378041 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506781367741501728169326308897380636839345651646232704515651867988668023994324798914302094407981011754056156078872449076357764083540400829302944444105998759142861751833062423 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P03AtanShifted.hi) = N3.frac (506781367741501728169326308897380636839345651646232704515651867988668023994324798914302094407981011754056156078872449076357764083540400829302944444105998759142861751833062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (83003279223789086052574015747754847473011635783031092718366746950805460393652158474988585013135429179190104496578093873157267027419308392600481574072248380615 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506781367741799739025625836769058165389114475497171597894012966324873615505144043150542071783919535793370211792338099776423367103855863522836210838111979908679658942098576361 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P03AtanShifted.lo) = N3.frac (506781367741799739025625836769058165389114475497171597894012966324873615505144043150542071783919535793370211792338099776423367103855863522836210838111979908679658942098576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082P03AtanPositive.lo = N3.frac (506781367741501728169326308897380636839345651646232704515651867988668023994324798914302094407981011754056156078872449076357764083540400829302944444105998759142861751833062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f05094a89bc4e17a
  have hBridge46 : q11EdgeS000G024082P03AtanPositive.hi = N3.frac (506781367741799739025625836769058165389114475497171597894012966324873615505144043150542071783919535793370211792338099776423367103855863522836210838111979908679658942098576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1e1f66af2c6b506
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506781367741501728169326308897380636839345651646232704515651867988668023994324798914302094407981011754056156078872449076357764083540400829302944444105998759142861751833062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506781367741501728169326308897380636839345651646232704515651867988668023994324798914302094407981011754056156078872449076357764083540400829302944444105998759142861751833062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P03AtanShifted.hi) = q11EdgeS000G024082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506781367741799739025625836769058165389114475497171597894012966324873615505144043150542071783919535793370211792338099776423367103855863522836210838111979908679658942098576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506781367741799739025625836769058165389114475497171597894012966324873615505144043150542071783919535793370211792338099776423367103855863522836210838111979908679658942098576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P03AtanShifted.lo) = q11EdgeS000G024082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082P03AtanValue_exact : atanI q11EdgeS000G024082P03AtanArgument = q11EdgeS000G024082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082P03AtanArgument q11EdgeS000G024082P03AtanMagnitude q11EdgeS000G024082P03AtanPositive q11EdgeS000G024082P03AtanValue
    q11EdgeS000G024082P03AtanMagnitude_exact q11EdgeS000G024082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P03AtanArgument = N3.frac (2226407754260360706399) (53796327912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53796327912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53796327912499999999 rfl
  have hInt7 : (0 : Int) * 53796327912500000000 ≤ (2226407754260360706399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226407754260360706399 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P03AtanPositive.lo = N3.frac (506781367741501728169326308897380636839345651646232704515651867988668023994324798914302094407981011754056156078872449076357764083540400829302944444105998759142861751833062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f05094a89bc4e17a
  have hBridge10 : q11EdgeS000G024082P03AtanPositive.hi = N3.frac (506781367741799739025625836769058165389114475497171597894012966324873615505144043150542071783919535793370211792338099776423367103855863522836210838111979908679658942098576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1e1f66af2c6b506
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1700546674381 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (506781367741501728169326308897380636839345651646232704515651867988668023994324798914302094407981011754056156078872449076357764083540400829302944444105998759142861751833062423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7041919413879681679412597618031096509681302811838203824848681024581216493595791707813398847169753872844342658678441525401945457493780996330913699080861688901416527748661248 rfl
  have hInt13 : (506781367741501728169326308897380636839345651646232704515651867988668023994324798914302094407981011754056156078872449076357764083540400829302944444105998759142861751833062423 : Int) * 1099511627776 < ((1700546674381 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 320624480436524119508907691034411578627204565997072581602428784921841776526512131236001937394653252257959414422490321582620701922749346848307271912615675911098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G024082P03AtanPositive.lo) = N3.frac (1700546674381) 1099511627776 := root129_rdn_cert (1700546674381 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1700546674383 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (506781367741799739025625836769058165389114475497171597894012966324873615505144043150542071783919535793370211792338099776423367103855863522836210838111979908679658942098576361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7041921268289394499532572482620562215630878352846505154186452531952568967811283147577724778450763731011229069674805271455681266613814831446831294559871167319828135344603135 rfl
  have hInt17 : (506781367741799739025625836769058165389114475497171597894012966324873615505144043150542071783919535793370211792338099776423367103855863522836210838111979908679658942098576361 : Int) * 1099511627776 ≤ (1700546674383 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 320624478582114406688787716169822112921254990456064280273091013414470424052296639796237611463372242399792528011493957836566966113629313013191354317136666432680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G024082P03AtanPositive.hi) = N3.frac (1700546674383) 1099511627776 := root129_rup_cert (1700546674383 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082P03AtanValue.lo = N3.frac (1700546674381) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G024082P03AtanValue.hi = N3.frac (1700546674383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700546674381 : Int) * 1099511627776 = (1700546674381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082P03AtanPositive.lo) = q11EdgeS000G024082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700546674383 : Int) * 1099511627776 = (1700546674383 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082P03AtanPositive.hi) = q11EdgeS000G024082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082P03 : EV := ⟨⟨((-377287790043 : Rat) / 549755813888), ((-754575580081 : Rat) / 1099511627776)⟩, ⟨((79327642783 : Rat) / 137438953472), ((1269242284533 : Rat) / 2199023255552)⟩, ⟨((1700546674381 : Rat) / 1099511627776), ((1700546674383 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G024082P03AtU_exact : edge q11EdgeS000G024082P03U q11EdgeS000G024082Y = q11EdgeS000G024082P03 := by
  refine q11Edge082_exact q11EdgeS000G024082P03U q11EdgeS000G024082Y q11EdgeS000G024082P03LogArgument q11EdgeS000G024082P03AtanArgument q11EdgeS000G024082P03LogValue q11EdgeS000G024082P03AtanValue q11EdgeS000G024082P03
    q11EdgeS000G024082P03LogArgument_exact q11EdgeS000G024082P03AtanArgument_exact q11EdgeS000G024082P03LogValue_exact q11EdgeS000G024082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P03U = N3.frac (2226407754260360706399) (1250441493472186911250) := rfl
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
  have hInt17 : 0 < (1250441493472186911250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250441493472186911249 rfl
  have hInt18 : (0 : Int) * 1250441493472186911250 ≤ (2226407754260360706399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226407754260360706399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082P03LogValue.lo = N3.frac (79327642783) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G024082P03LogValue.hi = N3.frac (1269242284533) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79327642783 : Int) * (137438953472 : Int) = (79327642783 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.lo) = N3.frac (79327642783) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269242284533 : Int) * (2199023255552 : Int) = (1269242284533 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.hi) = N3.frac (1269242284533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082P03AtanValue.lo = N3.frac (1700546674381) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G024082P03AtanValue.hi = N3.frac (1700546674383) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79327642783 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-58111310689 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.lo) - (1 : Rat)) = N3.frac (-58111310689) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250441493472186911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171859370240782088621376143360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226407754260360706399 : Int) * (-58111310689 : Int) * (171859370240782088621376143360000 : Int) = (-129379472728222584406759799398911 : Int) * 1250441493472186911250 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.lo) - (1 : Rat))) = N3.frac (-129379472728222584406759799398911) (171859370240782088621376143360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (1700546674381 : Int) * (8592968512039104431068807168 : Int) = (571769790784447743497890625 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082P03AtanValue.lo) = N3.frac (571769790784447743497890625) (8592968512039104431068807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171859370240782088621376143360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171859370240782088621376143360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129379472728222584406759799398911 : Int) * 8592968512039104431068807168 + (571769790784447743497890625 : Int) * 171859370240782088621376143360000) * (171859370240782088621376143360000 : Int) = (-117944076912533629536801986898911 : Int) * 171859370240782088621376143360000 * 8592968512039104431068807168 := rfl
  have hBridge57 : ((q11EdgeS000G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P03AtanValue.lo)) = N3.frac (-117944076912533629536801986898911) (171859370240782088621376143360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269242284533 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929780971019 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929780971019) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250441493472186911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749749923852513417942018293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226407754260360706399 : Int) * (-929780971019 : Int) * (2749749923852513417942018293760000 : Int) = (-2070071563640429311736854986850581 : Int) * 1250441493472186911250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2070071563640429311736854986850581) (2749749923852513417942018293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (1700546674383 : Int) * (8592968512039104431068807168 : Int) = (571769790785120197596796875 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082P03AtanValue.hi) = N3.frac (571769790785120197596796875) (8592968512039104431068807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749749923852513417942018293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749749923852513417942018293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2070071563640429311736854986850581 : Int) * 8592968512039104431068807168 + (571769790785120197596796875 : Int) * 2749749923852513417942018293760000) * (2749749923852513417942018293760000 : Int) = (-1887105230589190848505879986850581 : Int) * 2749749923852513417942018293760000 * 8592968512039104431068807168 := rfl
  have hBridge77 : ((q11EdgeS000G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P03AtanValue.hi)) = N3.frac (-1887105230589190848505879986850581) (2749749923852513417942018293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171859370240782088621376143360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-754575580086 : Int) * 171859370240782088621376143360000 ≤ (-117944076912533629536801986898911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15198627443057882860837157208064 rfl
  have hInt80 : (-117944076912533629536801986898911 : Int) * 1099511627776 < ((-754575580086 : Int)+1) * 171859370240782088621376143360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156660742797724205760538986151935 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P03AtanValue.lo))) = N3.frac (-754575580086) 1099511627776 := root129_rdn_cert (-754575580086 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749749923852513417942018293760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-754575580081 : Int)-1) * 2749749923852513417942018293760000 < (-1887105230589190848505879986850581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1720583165864238806424089886982143 rfl
  have hInt84 : (-1887105230589190848505879986850581 : Int) * 1099511627776 ≤ (-754575580081 : Int) * 2749749923852513417942018293760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1029166757988274611517928406777856 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P03AtanValue.hi))) = N3.frac (-754575580081) 1099511627776 := root129_rup_cert (-754575580081 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082P03.g.lo = N3.frac (-377287790043) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-754575580086 : Int) * 549755813888 = (-377287790043 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P03AtanValue.lo))) = q11EdgeS000G024082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082P03.g.hi = N3.frac (-754575580081) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-754575580081 : Int) * 1099511627776 = (-754575580081 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P03AtanValue.hi))) = q11EdgeS000G024082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082P03.l.lo = N3.frac (79327642783) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79327642783 : Int) * 137438953472 = (79327642783 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.lo) = q11EdgeS000G024082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082P03.l.hi = N3.frac (1269242284533) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269242284533 : Int) * 2199023255552 = (1269242284533 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P03LogValue.hi) = q11EdgeS000G024082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082P03.a.lo = N3.frac (1700546674381) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1700546674381 : Int) * 1099511627776 = (1700546674381 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G024082P03AtanValue.lo = q11EdgeS000G024082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082P03.a.hi = N3.frac (1700546674383) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1700546674383 : Int) * 1099511627776 = (1700546674383 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G024082P03AtanValue.hi = q11EdgeS000G024082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082P03_exact : edge (q11EdgeS000G024082X - pinnedEdge 3) q11EdgeS000G024082Y = q11EdgeS000G024082P03 := by
  rw [q11EdgeS000G024082P03U_exact]
  exact q11EdgeS000G024082P03AtU_exact

end Li2Lean.P0.Q11Data
end
