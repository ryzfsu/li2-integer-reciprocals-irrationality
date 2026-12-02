/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G000.Coordinates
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
def q11EdgeS001G000082E0U : Rat := ((3007818720256179521441 : Rat) / 1251206922395609045000)
def q11EdgeS001G000082E0LogArgument : Rat := ((9054884981092038261713015298245739778716481 : Rat) / 1565518762650691635176125496485812025000000)
def q11EdgeS001G000082E0AtanArgument : Rat := ((3007818720256179521441 : Rat) / 88946765925000000000)
theorem q11EdgeS001G000082E0U_exact : q11EdgeS001G000082X = q11EdgeS001G000082E0U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : q11EdgeS001G000082E0U = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007818720256179521441 : Int) * 1251206922395609045000 = (3007818720256179521441 : Int) * 1251206922395609045000 := rfl
  have hBridge6 : q11EdgeS001G000082X = q11EdgeS001G000082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G000082E0LogArgument_exact : q11EdgeS001G000082E0U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082E0LogArgument := by
  have hBridge1 : q11EdgeS001G000082E0U = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hInt2 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007818720256179521441 : Int) * (3007818720256179521441 : Int) * (1565518762650691635176125496485812025000000 : Int) = (9046973453923521520607390298245739778716481 : Int) * 1251206922395609045000 * 1251206922395609045000 := rfl
  have hBridge6 : (q11EdgeS001G000082E0U * q11EdgeS001G000082E0U) = N3.frac (9046973453923521520607390298245739778716481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0U ^ 2) = (q11EdgeS001G000082E0U * q11EdgeS001G000082E0U) := pow_two q11EdgeS001G000082E0U
  have hBridge8 : (q11EdgeS001G000082E0U ^ 2) = N3.frac (9046973453923521520607390298245739778716481) (1565518762650691635176125496485812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt10 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17789353185000000 : Int) * (17789353185000000 : Int) * (62620750506027665407045019859432481 : Int) = (316461086740669644225000000000000 : Int) * 250241384479121809 * 250241384479121809 := rfl
  have hBridge14 : (q11EdgeS001G000082Y * q11EdgeS001G000082Y) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G000082Y ^ 2) = (q11EdgeS001G000082Y * q11EdgeS001G000082Y) := pow_two q11EdgeS001G000082Y
  have hBridge16 : (q11EdgeS001G000082Y ^ 2) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := hBridge15.trans hBridge14
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9046973453923521520607390298245739778716481 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 1565518762650691635176125496485812025000000) * (1565518762650691635176125496485812025000000 : Int) = (9054884981092038261713015298245739778716481 : Int) * 1565518762650691635176125496485812025000000 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082E0U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (9054884981092038261713015298245739778716481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082E0LogArgument = N3.frac (9054884981092038261713015298245739778716481) (1565518762650691635176125496485812025000000) := rfl
  have hInt23 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9054884981092038261713015298245739778716481 : Int) * 1565518762650691635176125496485812025000000 = (9054884981092038261713015298245739778716481 : Int) * 1565518762650691635176125496485812025000000 := rfl
  have hBridge26 : ((q11EdgeS001G000082E0U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082E0AtanArgument_exact : q11EdgeS001G000082E0U / q11EdgeS001G000082Y = q11EdgeS001G000082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G000082E0U = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007818720256179521441 : Int) * 250241384479121809 * (88946765925000000000 : Int) = (3007818720256179521441 : Int) * 1251206922395609045000 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082E0U / q11EdgeS001G000082Y) = N3.frac (3007818720256179521441) (88946765925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082E0AtanArgument = N3.frac (3007818720256179521441) (88946765925000000000) := rfl
  have hInt10 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007818720256179521441 : Int) * 88946765925000000000 = (3007818720256179521441 : Int) * 88946765925000000000 := rfl
  have hBridge13 : (q11EdgeS001G000082E0U / q11EdgeS001G000082Y) = q11EdgeS001G000082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082E0LogK : Int := 3
def q11EdgeS001G000082E0LogDown : Rat := ((794940274943 : Rat) / 1099511627776)
def q11EdgeS001G000082E0LogUp : Rat := ((3105235449 : Rat) / 4294967296)
def q11EdgeS001G000082E0LogY : Rat := ((-304571352833 : Rat) / 1894451902719)
theorem q11EdgeS001G000082E0LogK_exact : logRed q11EdgeS001G000082E0LogArgument = q11EdgeS001G000082E0LogK := by
  have hBridge1 : q11EdgeS001G000082E0LogArgument = N3.frac (9054884981092038261713015298245739778716481) (1565518762650691635176125496485812025000000) := rfl
  have hInt2 : (1565518762650691635176125496485812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-353238298548460240465552884184500060558079 : Int) * 9054884981092038261713015298245739778716481 + (2043113273747862917078858257355969369643647 : Int) * 1565518762650691635176125496485812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082E0LogArgument.num = (9054884981092038261713015298245739778716481 : Int) ∧ q11EdgeS001G000082E0LogArgument.den = (1565518762650691635176125496485812025000000 : Nat) := N3.canonical hInt2 (-353238298548460240465552884184500060558079) (2043113273747862917078858257355969369643647) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9054884981092038261713015298245739778716481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9054884981092038261713015298245739778716481 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9054884981092038261713015298245739778716481 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565518762650691635176125496485812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565518762650691635176125496485812025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565518762650691635176125496485812025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6262075050602766540704501985943248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9054884981092038261713015298245739778716481 : Int) * 1 * (6262075050602766540704501985943248100000000 : Int) = (9054884981092038261713015298245739778716481 : Int) * 1565518762650691635176125496485812025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082E0LogArgument / pow2z (2 : Int)) = N3.frac (9054884981092038261713015298245739778716481) (6262075050602766540704501985943248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6262075050602766540704501985943248100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6262075050602766540704501985943248099999999 rfl
  have hInt41 : (4 : Int) * 6262075050602766540704501985943248100000000 < (9054884981092038261713015298245739778716481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2116354740865048622321037950964226936149442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G000082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G000082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9054884981092038261713015298245739778716481 : Int) - (Nat.log2 1565518762650691635176125496485812025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G000082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G000082E0LogDown_exact : rdn (q11EdgeS001G000082E0LogArgument / pow2z q11EdgeS001G000082E0LogK) = q11EdgeS001G000082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G000082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G000082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E0LogArgument = N3.frac (9054884981092038261713015298245739778716481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12524150101205533081409003971886496200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9054884981092038261713015298245739778716481 : Int) * 1 * (12524150101205533081409003971886496200000000 : Int) = (9054884981092038261713015298245739778716481 : Int) * 1565518762650691635176125496485812025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E0LogArgument / pow2z q11EdgeS001G000082E0LogK) = N3.frac (9054884981092038261713015298245739778716481) (12524150101205533081409003971886496200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12524150101205533081409003971886496200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794940274943 : Int) * 12524150101205533081409003971886496200000000 ≤ (9054884981092038261713015298245739778716481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5234227721595329492133129736947347708576256 rfl
  have hInt18 : (9054884981092038261713015298245739778716481 : Int) * 1099511627776 < ((794940274943 : Int)+1) * 12524150101205533081409003971886496200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7289922379610203589275874234939148491423743 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082E0LogArgument / pow2z q11EdgeS001G000082E0LogK)) = N3.frac (794940274943) 1099511627776 := root129_rdn_cert (794940274943 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082E0LogDown = N3.frac (794940274943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794940274943 : Int) * 1099511627776 = (794940274943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082E0LogArgument / pow2z q11EdgeS001G000082E0LogK)) = q11EdgeS001G000082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082E0LogUp_exact : rup (q11EdgeS001G000082E0LogArgument / pow2z q11EdgeS001G000082E0LogK) = q11EdgeS001G000082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G000082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G000082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E0LogArgument = N3.frac (9054884981092038261713015298245739778716481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12524150101205533081409003971886496200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9054884981092038261713015298245739778716481 : Int) * 1 * (12524150101205533081409003971886496200000000 : Int) = (9054884981092038261713015298245739778716481 : Int) * 1565518762650691635176125496485812025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E0LogArgument / pow2z q11EdgeS001G000082E0LogK) = N3.frac (9054884981092038261713015298245739778716481) (12524150101205533081409003971886496200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12524150101205533081409003971886496200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794940274944 : Int)-1) * 12524150101205533081409003971886496200000000 < (9054884981092038261713015298245739778716481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5234227721595329492133129736947347708576255 rfl
  have hInt18 : (9054884981092038261713015298245739778716481 : Int) * 1099511627776 ≤ (794940274944 : Int) * 12524150101205533081409003971886496200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7289922379610203589275874234939148491423744 rfl
  have hBridge19 : (rup (q11EdgeS001G000082E0LogArgument / pow2z q11EdgeS001G000082E0LogK)) = N3.frac (794940274944) 1099511627776 := root129_rup_cert (794940274944 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082E0LogUp = N3.frac (3105235449) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794940274944 : Int) * 4294967296 = (3105235449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082E0LogArgument / pow2z q11EdgeS001G000082E0LogK)) = q11EdgeS001G000082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082E0LogY_exact : logCoordinate q11EdgeS001G000082E0LogDown = q11EdgeS001G000082E0LogY := by
  have hBridge1 : q11EdgeS001G000082E0LogDown = N3.frac (794940274943) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794940274943 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304571352833 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082E0LogDown - (1 : Rat)) = N3.frac (-304571352833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794940274943 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894451902719 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082E0LogDown + (1 : Rat)) = N3.frac (1894451902719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304571352833 : Int) * 1099511627776 * (1894451902719 : Int) = (-304571352833 : Int) * 1099511627776 * (1894451902719 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082E0LogDown - (1 : Rat)) / (q11EdgeS001G000082E0LogDown + (1 : Rat))) = N3.frac (-304571352833) (1894451902719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082E0LogDown = ((q11EdgeS001G000082E0LogDown - (1 : Rat)) / (q11EdgeS001G000082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082E0LogDown = N3.frac (-304571352833) (1894451902719) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt23 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304571352833 : Int) * 1894451902719 = (-304571352833 : Int) * 1894451902719 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082E0LogDown = q11EdgeS001G000082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082E0LogH0 : Rat := ((7007562097514970992276420706003966442467466686977872226688022257905131909681863393307737591532364712690533998553381289584524 : Rat) / 6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345)
def q11EdgeS001G000082E0LogH1 : Rat := ((655394198933835176315363739240226578371097075542503306349145444931328408284952319889241248391213611 : Rat) / 1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145)
def q11EdgeS001G000082E0LogH2 : Rat := ((109896731377908023899504865738876363542446791674725636685367215590068820064 : Rat) / 539322192816742864950785664482596913402008053909513811388182394520847662945)
def q11EdgeS001G000082E0LogH3 : Rat := ((4381654932087411887913542423993511602226422202455 : Rat) / 30054611605194497085689782360071494977635175077549)
def q11EdgeS001G000082E0LogH4 : Rat := ((135735021917746625689076 : Rat) / 1196316003905213146530987)
def q11EdgeS001G000082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082E0LogP1 : Rat := ((92763708966523777125889 : Rat) / 3588948011715639439592961)
def q11EdgeS001G000082E0LogP2 : Rat := ((8605105701225923806894304622519152541354040321 : Rat) / 12880547830797641608152763868602069276129360747521)
def q11EdgeS001G000082E0LogP3 : Rat := ((798241520894696102969393220641749156425511804690439607541731198970369 : Rat) / 46227616527149388424353056955651164005886404620815469547558490958929799681)
def q11EdgeS001G000082E0LogP4 : Rat := ((74047844129270897878446649189862040075474202509175618326377011608083685869652555870893783041 : Rat) / 165908512421465830670655818047506104395930864050166297791402914753112291181678308732591191907645441)
def q11EdgeS001G000082E0LogP5 : Rat := ((6868952662406201819546037982274125176844806185629268017440153463522822876483339167409441697515150184636813310248449 : Rat) / 595437025781719261542912610299936860692040519450602403278051022088982092537707373067858218304302914387682579952896947340801)
def q11EdgeS001G000082E0LogP6 : Rat := ((637189525680277555145211032514149520734157653165649576378736355229661711121054513040638664825539696693437112998305445947839526685739996161 : Rat) / 2136992529781175283318154046913394799511102346850780197954291826230674192139114983965560621994929003253697824143701923292537956208044096242787701761)
theorem q11EdgeS001G000082E0LogH6_exact : hsum (q11EdgeS001G000082E0LogY ^ 2) 6 0 = q11EdgeS001G000082E0LogH6 := by
  have hBridge1 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt2 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge6 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge8 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082E0LogH5_exact : hsum (q11EdgeS001G000082E0LogY ^ 2) 5 1 = q11EdgeS001G000082E0LogH5 := by
  have hBridge1 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt2 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge6 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge8 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92763708966523777125889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3588948011715639439592961 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH6)) = q11EdgeS001G000082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082E0LogY ^ 2) 5 0 q11EdgeS001G000082E0LogH6 q11EdgeS001G000082E0LogH5 q11EdgeS001G000082E0LogH6_exact hBridge32
theorem q11EdgeS001G000082E0LogH4_exact : hsum (q11EdgeS001G000082E0LogY ^ 2) 4 2 = q11EdgeS001G000082E0LogH4 := by
  have hBridge1 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt2 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge6 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge8 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E0LogH4 = N3.frac (135735021917746625689076) (1196316003905213146530987) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92763708966523777125889 : Int) * (1 : Int) * (3588948011715639439592961 : Int) = (8433064451502161556899 : Int) * 3588948011715639439592961 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH5) = N3.frac (8433064451502161556899) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1196316003905213146530987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3588948011715639439592961 + (8433064451502161556899 : Int) * 9) * (1196316003905213146530987 : Int) = (135735021917746625689076 : Int) * 9 * 3588948011715639439592961 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH5)) = N3.frac (135735021917746625689076) (1196316003905213146530987) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1196316003905213146530987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1196316003905213146530987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135735021917746625689076 : Int) * 1196316003905213146530987 = (135735021917746625689076 : Int) * 1196316003905213146530987 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH5)) = q11EdgeS001G000082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082E0LogY ^ 2) 4 1 q11EdgeS001G000082E0LogH5 q11EdgeS001G000082E0LogH4 q11EdgeS001G000082E0LogH5_exact hBridge32
theorem q11EdgeS001G000082E0LogH3_exact : hsum (q11EdgeS001G000082E0LogY ^ 2) 3 3 = q11EdgeS001G000082E0LogH3 := by
  have hBridge1 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt2 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge6 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge8 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E0LogH3 = N3.frac (4381654932087411887913542423993511602226422202455) (30054611605194497085689782360071494977635175077549) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082E0LogH4 = N3.frac (135735021917746625689076) (1196316003905213146530987) := rfl
  have hInt19 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1196316003905213146530987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4293515943599213869384254622867356425376453582507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92763708966523777125889 : Int) * (135735021917746625689076 : Int) * (4293515943599213869384254622867356425376453582507 : Int) = (12591284069742574075612543018022168121424088564 : Int) * 3588948011715639439592961 * 1196316003905213146530987 := rfl
  have hBridge23 : ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH4) = N3.frac (12591284069742574075612543018022168121424088564) (4293515943599213869384254622867356425376453582507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4293515943599213869384254622867356425376453582507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30054611605194497085689782360071494977635175077549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4293515943599213869384254622867356425376453582507 + (12591284069742574075612543018022168121424088564 : Int) * 7) * (30054611605194497085689782360071494977635175077549 : Int) = (4381654932087411887913542423993511602226422202455 : Int) * 7 * 4293515943599213869384254622867356425376453582507 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH4)) = N3.frac (4381654932087411887913542423993511602226422202455) (30054611605194497085689782360071494977635175077549) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30054611605194497085689782360071494977635175077549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30054611605194497085689782360071494977635175077549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4381654932087411887913542423993511602226422202455 : Int) * 30054611605194497085689782360071494977635175077549 = (4381654932087411887913542423993511602226422202455 : Int) * 30054611605194497085689782360071494977635175077549 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH4)) = q11EdgeS001G000082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082E0LogY ^ 2) 3 2 q11EdgeS001G000082E0LogH4 q11EdgeS001G000082E0LogH3 q11EdgeS001G000082E0LogH4_exact hBridge32
theorem q11EdgeS001G000082E0LogH2_exact : hsum (q11EdgeS001G000082E0LogY ^ 2) 2 4 = q11EdgeS001G000082E0LogH2 := by
  have hBridge1 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt2 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge6 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge8 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E0LogH2 = N3.frac (109896731377908023899504865738876363542446791674725636685367215590068820064) (539322192816742864950785664482596913402008053909513811388182394520847662945) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082E0LogH3 = N3.frac (4381654932087411887913542423993511602226422202455) (30054611605194497085689782360071494977635175077549) := rfl
  have hInt19 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30054611605194497085689782360071494977635175077549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107864438563348572990157132896519382680401610781902762277636478904169532589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92763708966523777125889 : Int) * (4381654932087411887913542423993511602226422202455 : Int) * (107864438563348572990157132896519382680401610781902762277636478904169532589 : Int) = (406458562911890181869546568471396172409036178564574881546147337179857495 : Int) * 3588948011715639439592961 * 30054611605194497085689782360071494977635175077549 := rfl
  have hBridge23 : ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH3) = N3.frac (406458562911890181869546568471396172409036178564574881546147337179857495) (107864438563348572990157132896519382680401610781902762277636478904169532589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (107864438563348572990157132896519382680401610781902762277636478904169532589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (539322192816742864950785664482596913402008053909513811388182394520847662945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 107864438563348572990157132896519382680401610781902762277636478904169532589 + (406458562911890181869546568471396172409036178564574881546147337179857495 : Int) * 5) * (539322192816742864950785664482596913402008053909513811388182394520847662945 : Int) = (109896731377908023899504865738876363542446791674725636685367215590068820064 : Int) * 5 * 107864438563348572990157132896519382680401610781902762277636478904169532589 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH3)) = N3.frac (109896731377908023899504865738876363542446791674725636685367215590068820064) (539322192816742864950785664482596913402008053909513811388182394520847662945) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (539322192816742864950785664482596913402008053909513811388182394520847662945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (539322192816742864950785664482596913402008053909513811388182394520847662945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109896731377908023899504865738876363542446791674725636685367215590068820064 : Int) * 539322192816742864950785664482596913402008053909513811388182394520847662945 = (109896731377908023899504865738876363542446791674725636685367215590068820064 : Int) * 539322192816742864950785664482596913402008053909513811388182394520847662945 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH3)) = q11EdgeS001G000082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082E0LogY ^ 2) 2 3 q11EdgeS001G000082E0LogH3 q11EdgeS001G000082E0LogH2 q11EdgeS001G000082E0LogH3_exact hBridge32
theorem q11EdgeS001G000082E0LogH1_exact : hsum (q11EdgeS001G000082E0LogY ^ 2) 1 5 = q11EdgeS001G000082E0LogH1 := by
  have hBridge1 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt2 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge6 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge8 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E0LogH1 = N3.frac (655394198933835176315363739240226578371097075542503306349145444931328408284952319889241248391213611) (1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082E0LogH2 = N3.frac (109896731377908023899504865738876363542446791674725636685367215590068820064) (539322192816742864950785664482596913402008053909513811388182394520847662945) := rfl
  have hInt19 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (539322192816742864950785664482596913402008053909513811388182394520847662945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92763708966523777125889 : Int) * (109896731377908023899504865738876363542446791674725636685367215590068820064 : Int) * (1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145 : Int) = (10194428405912501485035557944369505720254826458523259382578554224780609245092230373608835417036896 : Int) * 3588948011715639439592961 * 539322192816742864950785664482596913402008053909513811388182394520847662945 := rfl
  have hBridge23 : ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH2) = N3.frac (10194428405912501485035557944369505720254826458523259382578554224780609245092230373608835417036896) (1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145 + (10194428405912501485035557944369505720254826458523259382578554224780609245092230373608835417036896 : Int) * 3) * (1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145 : Int) = (655394198933835176315363739240226578371097075542503306349145444931328408284952319889241248391213611 : Int) * 3 * 1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH2)) = N3.frac (655394198933835176315363739240226578371097075542503306349145444931328408284952319889241248391213611) (1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (655394198933835176315363739240226578371097075542503306349145444931328408284952319889241248391213611 : Int) * 1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145 = (655394198933835176315363739240226578371097075542503306349145444931328408284952319889241248391213611 : Int) * 1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH2)) = q11EdgeS001G000082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082E0LogY ^ 2) 1 4 q11EdgeS001G000082E0LogH2 q11EdgeS001G000082E0LogH1 q11EdgeS001G000082E0LogH2_exact hBridge32
theorem q11EdgeS001G000082E0LogH0_exact : hsum (q11EdgeS001G000082E0LogY ^ 2) 0 6 = q11EdgeS001G000082E0LogH0 := by
  have hBridge1 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt2 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge6 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge8 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E0LogH0 = N3.frac (7007562097514970992276420706003966442467466686977872226688022257905131909681863393307737591532364712690533998553381289584524) (6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082E0LogH1 = N3.frac (655394198933835176315363739240226578371097075542503306349145444931328408284952319889241248391213611) (1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145) := rfl
  have hInt19 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92763708966523777125889 : Int) * (655394198933835176315363739240226578371097075542503306349145444931328408284952319889241248391213611 : Int) * (6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345 : Int) = (60796796728246274275773585838036401060327293387510855110760333533674163408610707516058377982164044834237232436250237275179 : Int) * 3588948011715639439592961 * 1935599311583768024490984543887571217952526747251940140899700672119643397119580268546897238922530145 := rfl
  have hBridge23 : ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH1) = N3.frac (60796796728246274275773585838036401060327293387510855110760333533674163408610707516058377982164044834237232436250237275179) (6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345 + (60796796728246274275773585838036401060327293387510855110760333533674163408610707516058377982164044834237232436250237275179 : Int) * 1) * (6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345 : Int) = (7007562097514970992276420706003966442467466686977872226688022257905131909681863393307737591532364712690533998553381289584524 : Int) * 1 * 6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH1)) = N3.frac (7007562097514970992276420706003966442467466686977872226688022257905131909681863393307737591532364712690533998553381289584524) (6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7007562097514970992276420706003966442467466686977872226688022257905131909681863393307737591532364712690533998553381289584524 : Int) * 6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345 = (7007562097514970992276420706003966442467466686977872226688022257905131909681863393307737591532364712690533998553381289584524 : Int) * 6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082E0LogY ^ 2) * q11EdgeS001G000082E0LogH1)) = q11EdgeS001G000082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082E0LogY ^ 2) 0 5 q11EdgeS001G000082E0LogH1 q11EdgeS001G000082E0LogH0 q11EdgeS001G000082E0LogH1_exact hBridge32
theorem q11EdgeS001G000082E0LogP0_exact : (q11EdgeS001G000082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082E0LogP0 := by
  have hBridge1 : q11EdgeS001G000082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082E0LogP1_exact : (q11EdgeS001G000082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082E0LogP1 := by
  have hBridge1 : q11EdgeS001G000082E0LogP1 = N3.frac (92763708966523777125889) (3588948011715639439592961) := rfl
  have hBridge2 : q11EdgeS001G000082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt4 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge8 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge10 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92763708966523777125889 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1 * 3588948011715639439592961 := rfl
  have hBridge15 : (q11EdgeS001G000082E0LogP0 * (q11EdgeS001G000082E0LogY ^ 2)) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92763708966523777125889 : Int) * 3588948011715639439592961 = (92763708966523777125889 : Int) * 3588948011715639439592961 := rfl
  have hBridge19 : (q11EdgeS001G000082E0LogP0 * (q11EdgeS001G000082E0LogY ^ 2)) = q11EdgeS001G000082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E0LogY ^ 2) 0 q11EdgeS001G000082E0LogP0 q11EdgeS001G000082E0LogP1 q11EdgeS001G000082E0LogP0_exact hBridge19
theorem q11EdgeS001G000082E0LogP2_exact : (q11EdgeS001G000082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082E0LogP2 := by
  have hBridge1 : q11EdgeS001G000082E0LogP2 = N3.frac (8605105701225923806894304622519152541354040321) (12880547830797641608152763868602069276129360747521) := rfl
  have hBridge2 : q11EdgeS001G000082E0LogP1 = N3.frac (92763708966523777125889) (3588948011715639439592961) := rfl
  have hBridge3 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt4 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge8 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge10 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge9.trans hBridge8
  have hInt11 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12880547830797641608152763868602069276129360747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92763708966523777125889 : Int) * (92763708966523777125889 : Int) * (12880547830797641608152763868602069276129360747521 : Int) = (8605105701225923806894304622519152541354040321 : Int) * 3588948011715639439592961 * 3588948011715639439592961 := rfl
  have hBridge15 : (q11EdgeS001G000082E0LogP1 * (q11EdgeS001G000082E0LogY ^ 2)) = N3.frac (8605105701225923806894304622519152541354040321) (12880547830797641608152763868602069276129360747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12880547830797641608152763868602069276129360747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12880547830797641608152763868602069276129360747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8605105701225923806894304622519152541354040321 : Int) * 12880547830797641608152763868602069276129360747521 = (8605105701225923806894304622519152541354040321 : Int) * 12880547830797641608152763868602069276129360747521 := rfl
  have hBridge19 : (q11EdgeS001G000082E0LogP1 * (q11EdgeS001G000082E0LogY ^ 2)) = q11EdgeS001G000082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E0LogY ^ 2) 1 q11EdgeS001G000082E0LogP1 q11EdgeS001G000082E0LogP2 q11EdgeS001G000082E0LogP1_exact hBridge19
theorem q11EdgeS001G000082E0LogP3_exact : (q11EdgeS001G000082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082E0LogP3 := by
  have hBridge1 : q11EdgeS001G000082E0LogP3 = N3.frac (798241520894696102969393220641749156425511804690439607541731198970369) (46227616527149388424353056955651164005886404620815469547558490958929799681) := rfl
  have hBridge2 : q11EdgeS001G000082E0LogP2 = N3.frac (8605105701225923806894304622519152541354040321) (12880547830797641608152763868602069276129360747521) := rfl
  have hBridge3 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt4 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge8 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge10 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge9.trans hBridge8
  have hInt11 : (12880547830797641608152763868602069276129360747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46227616527149388424353056955651164005886404620815469547558490958929799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8605105701225923806894304622519152541354040321 : Int) * (92763708966523777125889 : Int) * (46227616527149388424353056955651164005886404620815469547558490958929799681 : Int) = (798241520894696102969393220641749156425511804690439607541731198970369 : Int) * 12880547830797641608152763868602069276129360747521 * 3588948011715639439592961 := rfl
  have hBridge15 : (q11EdgeS001G000082E0LogP2 * (q11EdgeS001G000082E0LogY ^ 2)) = N3.frac (798241520894696102969393220641749156425511804690439607541731198970369) (46227616527149388424353056955651164005886404620815469547558490958929799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46227616527149388424353056955651164005886404620815469547558490958929799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46227616527149388424353056955651164005886404620815469547558490958929799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (798241520894696102969393220641749156425511804690439607541731198970369 : Int) * 46227616527149388424353056955651164005886404620815469547558490958929799681 = (798241520894696102969393220641749156425511804690439607541731198970369 : Int) * 46227616527149388424353056955651164005886404620815469547558490958929799681 := rfl
  have hBridge19 : (q11EdgeS001G000082E0LogP2 * (q11EdgeS001G000082E0LogY ^ 2)) = q11EdgeS001G000082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E0LogY ^ 2) 2 q11EdgeS001G000082E0LogP2 q11EdgeS001G000082E0LogP3 q11EdgeS001G000082E0LogP2_exact hBridge19
theorem q11EdgeS001G000082E0LogP4_exact : (q11EdgeS001G000082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082E0LogP4 := by
  have hBridge1 : q11EdgeS001G000082E0LogP4 = N3.frac (74047844129270897878446649189862040075474202509175618326377011608083685869652555870893783041) (165908512421465830670655818047506104395930864050166297791402914753112291181678308732591191907645441) := rfl
  have hBridge2 : q11EdgeS001G000082E0LogP3 = N3.frac (798241520894696102969393220641749156425511804690439607541731198970369) (46227616527149388424353056955651164005886404620815469547558490958929799681) := rfl
  have hBridge3 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt4 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge8 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge10 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge9.trans hBridge8
  have hInt11 : (46227616527149388424353056955651164005886404620815469547558490958929799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165908512421465830670655818047506104395930864050166297791402914753112291181678308732591191907645441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (798241520894696102969393220641749156425511804690439607541731198970369 : Int) * (92763708966523777125889 : Int) * (165908512421465830670655818047506104395930864050166297791402914753112291181678308732591191907645441 : Int) = (74047844129270897878446649189862040075474202509175618326377011608083685869652555870893783041 : Int) * 46227616527149388424353056955651164005886404620815469547558490958929799681 * 3588948011715639439592961 := rfl
  have hBridge15 : (q11EdgeS001G000082E0LogP3 * (q11EdgeS001G000082E0LogY ^ 2)) = N3.frac (74047844129270897878446649189862040075474202509175618326377011608083685869652555870893783041) (165908512421465830670655818047506104395930864050166297791402914753112291181678308732591191907645441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165908512421465830670655818047506104395930864050166297791402914753112291181678308732591191907645441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165908512421465830670655818047506104395930864050166297791402914753112291181678308732591191907645441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74047844129270897878446649189862040075474202509175618326377011608083685869652555870893783041 : Int) * 165908512421465830670655818047506104395930864050166297791402914753112291181678308732591191907645441 = (74047844129270897878446649189862040075474202509175618326377011608083685869652555870893783041 : Int) * 165908512421465830670655818047506104395930864050166297791402914753112291181678308732591191907645441 := rfl
  have hBridge19 : (q11EdgeS001G000082E0LogP3 * (q11EdgeS001G000082E0LogY ^ 2)) = q11EdgeS001G000082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E0LogY ^ 2) 3 q11EdgeS001G000082E0LogP3 q11EdgeS001G000082E0LogP4 q11EdgeS001G000082E0LogP3_exact hBridge19
theorem q11EdgeS001G000082E0LogP5_exact : (q11EdgeS001G000082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082E0LogP5 := by
  have hBridge1 : q11EdgeS001G000082E0LogP5 = N3.frac (6868952662406201819546037982274125176844806185629268017440153463522822876483339167409441697515150184636813310248449) (595437025781719261542912610299936860692040519450602403278051022088982092537707373067858218304302914387682579952896947340801) := rfl
  have hBridge2 : q11EdgeS001G000082E0LogP4 = N3.frac (74047844129270897878446649189862040075474202509175618326377011608083685869652555870893783041) (165908512421465830670655818047506104395930864050166297791402914753112291181678308732591191907645441) := rfl
  have hBridge3 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt4 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge8 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge10 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge9.trans hBridge8
  have hInt11 : (165908512421465830670655818047506104395930864050166297791402914753112291181678308732591191907645441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595437025781719261542912610299936860692040519450602403278051022088982092537707373067858218304302914387682579952896947340801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74047844129270897878446649189862040075474202509175618326377011608083685869652555870893783041 : Int) * (92763708966523777125889 : Int) * (595437025781719261542912610299936860692040519450602403278051022088982092537707373067858218304302914387682579952896947340801 : Int) = (6868952662406201819546037982274125176844806185629268017440153463522822876483339167409441697515150184636813310248449 : Int) * 165908512421465830670655818047506104395930864050166297791402914753112291181678308732591191907645441 * 3588948011715639439592961 := rfl
  have hBridge15 : (q11EdgeS001G000082E0LogP4 * (q11EdgeS001G000082E0LogY ^ 2)) = N3.frac (6868952662406201819546037982274125176844806185629268017440153463522822876483339167409441697515150184636813310248449) (595437025781719261542912610299936860692040519450602403278051022088982092537707373067858218304302914387682579952896947340801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595437025781719261542912610299936860692040519450602403278051022088982092537707373067858218304302914387682579952896947340801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595437025781719261542912610299936860692040519450602403278051022088982092537707373067858218304302914387682579952896947340801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6868952662406201819546037982274125176844806185629268017440153463522822876483339167409441697515150184636813310248449 : Int) * 595437025781719261542912610299936860692040519450602403278051022088982092537707373067858218304302914387682579952896947340801 = (6868952662406201819546037982274125176844806185629268017440153463522822876483339167409441697515150184636813310248449 : Int) * 595437025781719261542912610299936860692040519450602403278051022088982092537707373067858218304302914387682579952896947340801 := rfl
  have hBridge19 : (q11EdgeS001G000082E0LogP4 * (q11EdgeS001G000082E0LogY ^ 2)) = q11EdgeS001G000082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E0LogY ^ 2) 4 q11EdgeS001G000082E0LogP4 q11EdgeS001G000082E0LogP5 q11EdgeS001G000082E0LogP4_exact hBridge19
theorem q11EdgeS001G000082E0LogP6_exact : (q11EdgeS001G000082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082E0LogP6 := by
  have hBridge1 : q11EdgeS001G000082E0LogP6 = N3.frac (637189525680277555145211032514149520734157653165649576378736355229661711121054513040638664825539696693437112998305445947839526685739996161) (2136992529781175283318154046913394799511102346850780197954291826230674192139114983965560621994929003253697824143701923292537956208044096242787701761) := rfl
  have hBridge2 : q11EdgeS001G000082E0LogP5 = N3.frac (6868952662406201819546037982274125176844806185629268017440153463522822876483339167409441697515150184636813310248449) (595437025781719261542912610299936860692040519450602403278051022088982092537707373067858218304302914387682579952896947340801) := rfl
  have hBridge3 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hInt4 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge8 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge10 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge9.trans hBridge8
  have hInt11 : (595437025781719261542912610299936860692040519450602403278051022088982092537707373067858218304302914387682579952896947340801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2136992529781175283318154046913394799511102346850780197954291826230674192139114983965560621994929003253697824143701923292537956208044096242787701761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6868952662406201819546037982274125176844806185629268017440153463522822876483339167409441697515150184636813310248449 : Int) * (92763708966523777125889 : Int) * (2136992529781175283318154046913394799511102346850780197954291826230674192139114983965560621994929003253697824143701923292537956208044096242787701761 : Int) = (637189525680277555145211032514149520734157653165649576378736355229661711121054513040638664825539696693437112998305445947839526685739996161 : Int) * 595437025781719261542912610299936860692040519450602403278051022088982092537707373067858218304302914387682579952896947340801 * 3588948011715639439592961 := rfl
  have hBridge15 : (q11EdgeS001G000082E0LogP5 * (q11EdgeS001G000082E0LogY ^ 2)) = N3.frac (637189525680277555145211032514149520734157653165649576378736355229661711121054513040638664825539696693437112998305445947839526685739996161) (2136992529781175283318154046913394799511102346850780197954291826230674192139114983965560621994929003253697824143701923292537956208044096242787701761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2136992529781175283318154046913394799511102346850780197954291826230674192139114983965560621994929003253697824143701923292537956208044096242787701761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2136992529781175283318154046913394799511102346850780197954291826230674192139114983965560621994929003253697824143701923292537956208044096242787701761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (637189525680277555145211032514149520734157653165649576378736355229661711121054513040638664825539696693437112998305445947839526685739996161 : Int) * 2136992529781175283318154046913394799511102346850780197954291826230674192139114983965560621994929003253697824143701923292537956208044096242787701761 = (637189525680277555145211032514149520734157653165649576378736355229661711121054513040638664825539696693437112998305445947839526685739996161 : Int) * 2136992529781175283318154046913394799511102346850780197954291826230674192139114983965560621994929003253697824143701923292537956208044096242787701761 := rfl
  have hBridge19 : (q11EdgeS001G000082E0LogP5 * (q11EdgeS001G000082E0LogY ^ 2)) = q11EdgeS001G000082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E0LogY ^ 2) 5 q11EdgeS001G000082E0LogP5 q11EdgeS001G000082E0LogP6 q11EdgeS001G000082E0LogP5_exact hBridge19
def q11EdgeS001G000082E0LogPositive : QI := ⟨((7538041877 : Rat) / 4294967296), ((1929738720731 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082E0LogPositive_exact : logPos q11EdgeS001G000082E0LogArgument q11EdgeS001G000082E0LogK = q11EdgeS001G000082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082E0LogArgument q11EdgeS001G000082E0LogK q11EdgeS001G000082E0LogDown q11EdgeS001G000082E0LogUp q11EdgeS001G000082E0LogY q11EdgeS001G000082E0LogH0 q11EdgeS001G000082E0LogP6 q11EdgeS001G000082E0LogPositive
    q11EdgeS001G000082E0LogDown_exact q11EdgeS001G000082E0LogUp_exact q11EdgeS001G000082E0LogY_exact q11EdgeS001G000082E0LogH0_exact q11EdgeS001G000082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082E0LogDown = N3.frac (794940274943) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082E0LogUp = N3.frac (3105235449) (4294967296) := rfl
  have hBridge6 : q11EdgeS001G000082E0LogY = N3.frac (-304571352833) (1894451902719) := rfl
  have hBridge7 : q11EdgeS001G000082E0LogH0 = N3.frac (7007562097514970992276420706003966442467466686977872226688022257905131909681863393307737591532364712690533998553381289584524) (6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345) := rfl
  have hBridge8 : q11EdgeS001G000082E0LogP6 = N3.frac (637189525680277555145211032514149520734157653165649576378736355229661711121054513040638664825539696693437112998305445947839526685739996161) (2136992529781175283318154046913394799511102346850780197954291826230674192139114983965560621994929003253697824143701923292537956208044096242787701761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794940274943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794940274942 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894451902719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894451902718 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304571352833 : Int) * 1 < (0 : Int) * 1894451902719 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304571352832 rfl
  have hBridge16 : q11EdgeS001G000082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G000082E0LogY) = N3.frac (304571352833) (1894451902719) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304571352833) (1894451902719))
  have hInt18 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304571352833 : Int) * (7007562097514970992276420706003966442467466686977872226688022257905131909681863393307737591532364712690533998553381289584524 : Int) * (13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055 : Int) = (-2134302668101389782588381848714681024846250591443211088418188986127381254305121904344037596939581486047707303212584204335228607180356492 : Int) * 1894451902719 * 6946765300786724718000647120165930041407139393590361371577261924371457746273252685791679213550200667856296766117131052309345 := rfl
  have hBridge22 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogH0) = N3.frac (-2134302668101389782588381848714681024846250591443211088418188986127381254305121904344037596939581486047707303212584204335228607180356492) (13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2134302668101389782588381848714681024846250591443211088418188986127381254305121904344037596939581486047707303212584204335228607180356492 : Int) * (13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055 : Int) = (-4268605336202779565176763697429362049692501182886422176836377972254762508610243808688075193879162972095414606425168408670457214360712984 : Int) * 1 * 13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogH0)) = N3.frac (-4268605336202779565176763697429362049692501182886422176836377972254762508610243808688075193879162972095414606425168408670457214360712984) (13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2136992529781175283318154046913394799511102346850780197954291826230674192139114983965560621994929003253697824143701923292537956208044096242787701761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4048429564140236788190130834009830766941447371956606843584155621594890037100114574118279496305834371783285984821706365461928316392856636340603920581899556988159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304571352833 : Int) * (637189525680277555145211032514149520734157653165649576378736355229661711121054513040638664825539696693437112998305445947839526685739996161 : Int) * (4048429564140236788190130834009830766941447371956606843584155621594890037100114574118279496305834371783285984821706365461928316392856636340603920581899556988159 : Int) = (194069675847459729597502683934111268744440979777362296522885092887337721765081214066327358452241477351264638378503778508884842596266235480451996474113 : Int) * 1894451902719 * 2136992529781175283318154046913394799511102346850780197954291826230674192139114983965560621994929003253697824143701923292537956208044096242787701761 := rfl
  have hBridge32 : ((-q11EdgeS001G000082E0LogY) * q11EdgeS001G000082E0LogP6) = N3.frac (194069675847459729597502683934111268744440979777362296522885092887337721765081214066327358452241477351264638378503778508884842596266235480451996474113) (4048429564140236788190130834009830766941447371956606843584155621594890037100114574118279496305834371783285984821706365461928316392856636340603920581899556988159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894451902719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304571352833 : Int) * (-304571352833 : Int) * (3588948011715639439592961 : Int) = (92763708966523777125889 : Int) * 1894451902719 * 1894451902719 := rfl
  have hBridge37 : (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) = N3.frac (92763708966523777125889) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G000082E0LogY ^ 2) = (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogY) := pow_two q11EdgeS001G000082E0LogY
  have hBridge39 : (q11EdgeS001G000082E0LogY ^ 2) = N3.frac (92763708966523777125889) (3588948011715639439592961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3588948011715639439592961 - (92763708966523777125889 : Int) * 1) * (3588948011715639439592961 : Int) = (3496184302749115662467072 : Int) * 1 * 3588948011715639439592961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G000082E0LogY ^ 2)) = N3.frac (3496184302749115662467072) (3588948011715639439592961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4048429564140236788190130834009830766941447371956606843584155621594890037100114574118279496305834371783285984821706365461928316392856636340603920581899556988159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3588948011715639439592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3943789613761058349100984940077747039610371077765293355193943104165152790089388189202454832653620321071501965809299718950992326552280907714346300744964576903168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3496184302749115662467072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (194069675847459729597502683934111268744440979777362296522885092887337721765081214066327358452241477351264638378503778508884842596266235480451996474113 : Int) * 3588948011715639439592961 * (3943789613761058349100984940077747039610371077765293355193943104165152790089388189202454832653620321071501965809299718950992326552280907714346300744964576903168 : Int) = (194069675847459729597502683934111268744440979777362296522885092887337721765081214066327358452241477351264638378503778508884842596266235480451996474113 : Int) * 4048429564140236788190130834009830766941447371956606843584155621594890037100114574118279496305834371783285984821706365461928316392856636340603920581899556988159 * (3496184302749115662467072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G000082E0LogY) * q11EdgeS001G000082E0LogP6) / ((1 : Rat) - (q11EdgeS001G000082E0LogY ^ 2))) = N3.frac (194069675847459729597502683934111268744440979777362296522885092887337721765081214066327358452241477351264638378503778508884842596266235480451996474113) (3943789613761058349100984940077747039610371077765293355193943104165152790089388189202454832653620321071501965809299718950992326552280907714346300744964576903168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3943789613761058349100984940077747039610371077765293355193943104165152790089388189202454832653620321071501965809299718950992326552280907714346300744964576903168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1971894806880529174550492470038873519805185538882646677596971552082576395044694094601227416326810160535750982904649859475496163276140453857173150372482288451584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (194069675847459729597502683934111268744440979777362296522885092887337721765081214066327358452241477351264638378503778508884842596266235480451996474113 : Int) * (1971894806880529174550492470038873519805185538882646677596971552082576395044694094601227416326810160535750982904649859475496163276140453857173150372482288451584 : Int) = (194069675847459729597502683934111268744440979777362296522885092887337721765081214066327358452241477351264638378503778508884842596266235480451996474113 : Int) * 1 * 3943789613761058349100984940077747039610371077765293355193943104165152790089388189202454832653620321071501965809299718950992326552280907714346300744964576903168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G000082E0LogY) * q11EdgeS001G000082E0LogP6) / ((1 : Rat) - (q11EdgeS001G000082E0LogY ^ 2)))) = N3.frac (194069675847459729597502683934111268744440979777362296522885092887337721765081214066327358452241477351264638378503778508884842596266235480451996474113) (1971894806880529174550492470038873519805185538882646677596971552082576395044694094601227416326810160535750982904649859475496163276140453857173150372482288451584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G000082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G000082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G000082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G000082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((3105235449 : Int) * 1099511627776 - (794940274943 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G000082E0LogUp - q11EdgeS001G000082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794940274943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794940274943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794940274943 : Int) = (1 : Int) * 1099511627776 * (794940274943 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G000082E0LogUp - q11EdgeS001G000082E0LogDown) / q11EdgeS001G000082E0LogDown) = N3.frac (1) (794940274943) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1971894806880529174550492470038873519805185538882646677596971552082576395044694094601227416326810160535750982904649859475496163276140453857173150372482288451584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4268605336202779565176763697429362049692501182886422176836377972254762508610243808688075193879162972095414606425168408670457214360712984 : Int) * 1971894806880529174550492470038873519805185538882646677596971552082576395044694094601227416326810160535750982904649859475496163276140453857173150372482288451584 - (194069675847459729597502683934111268744440979777362296522885092887337721765081214066327358452241477351264638378503778508884842596266235480451996474113 : Int) * 13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055) * (69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440 : Int) = (-22385746463387342632827206894784166177633502685809547554599281110462603586089478794590731941197920542608116859246044207036405519289138573581427802556383390888227 : Int) * 13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055 * 1971894806880529174550492470038873519805185538882646677596971552082576395044694094601227416326810160535750982904649859475496163276140453857173150372482288451584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082E0LogY) * q11EdgeS001G000082E0LogP6) / ((1 : Rat) - (q11EdgeS001G000082E0LogY ^ 2))))) = N3.frac (-22385746463387342632827206894784166177633502685809547554599281110462603586089478794590731941197920542608116859246044207036405519289138573581427802556383390888227) (69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G000082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6581909011918880568434451718460137671774052988137496348943138534821526892334393817047401387351832925677421989599489696659313746897212589740854288390815744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22385746463387342632827206894784166177633502685809547554599281110462603586089478794590731941197920542608116859246044207036405519289138573581427802556383390888227 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440) * (6581909011918880568434451718460137671774052988137496348943138534821526892334393817047401387351832925677421989599489696659313746897212589740854288390815744000000000000000000000 : Int) = (11551823877369547346084763270263306196324475487676338039203901762111829842639607436581565213439872163862335406491815403034883087513195313281764586596433912983563651462737761869 : Int) * 69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082E0LogY) * q11EdgeS001G000082E0LogP6) / ((1 : Rat) - (q11EdgeS001G000082E0LogY ^ 2))))) + ((q11EdgeS001G000082E0LogK : Rat) * L2.lo)) = N3.frac (11551823877369547346084763270263306196324475487676338039203901762111829842639607436581565213439872163862335406491815403034883087513195313281764586596433912983563651462737761869) (6581909011918880568434451718460137671774052988137496348943138534821526892334393817047401387351832925677421989599489696659313746897212589740854288390815744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1971894806880529174550492470038873519805185538882646677596971552082576395044694094601227416326810160535750982904649859475496163276140453857173150372482288451584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4268605336202779565176763697429362049692501182886422176836377972254762508610243808688075193879162972095414606425168408670457214360712984 : Int) * 1971894806880529174550492470038873519805185538882646677596971552082576395044694094601227416326810160535750982904649859475496163276140453857173150372482288451584 + (194069675847459729597502683934111268744440979777362296522885092887337721765081214066327358452241477351264638378503778508884842596266235480451996474113 : Int) * 13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055) * (69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440 : Int) = (-22385746449802465323505025822958978302245713873698678970183920353860647083975838271035046956555005450951213444657519520541141023667199591842791318924743637700317 : Int) * 13160312741817736989632394646271634001941997680338119933243342418741739605563075081895123742968259182244625951435725451668917354234609055 * 1971894806880529174550492470038873519805185538882646677596971552082576395044694094601227416326810160535750982904649859475496163276140453857173150372482288451584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082E0LogY) * q11EdgeS001G000082E0LogP6) / ((1 : Rat) - (q11EdgeS001G000082E0LogY ^ 2))))) = N3.frac (-22385746449802465323505025822958978302245713873698678970183920353860647083975838271035046956555005450951213444657519520541141023667199591842791318924743637700317) (69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794940274943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-22385746449802465323505025822958978302245713873698678970183920353860647083975838271035046956555005450951213444657519520541141023667199591842791318924743637700317 : Int) * 794940274943 + (1 : Int) * 69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440) * (69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440 : Int) = (-22385746449715645822196242301223502140605416161513095640096045659713463684708164196294247447344997778869925585733294436637392940373576047026922657672795403030237 : Int) * 69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440 * 794940274943 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082E0LogY) * q11EdgeS001G000082E0LogP6) / ((1 : Rat) - (q11EdgeS001G000082E0LogY ^ 2))))) + ((q11EdgeS001G000082E0LogUp - q11EdgeS001G000082E0LogDown) / q11EdgeS001G000082E0LogDown)) = N3.frac (-22385746449715645822196242301223502140605416161513095640096045659713463684708164196294247447344997778869925585733294436637392940373576047026922657672795403030237) (69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G000082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6581909011918880568434451718460137671774052988137496348943138534821526892334393817047401387351832925677421989599489696659313746897212589740854288390815744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22385746449715645822196242301223502140605416161513095640096045659713463684708164196294247447344997778869925585733294436637392940373576047026922657672795403030237 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440) * (6581909011918880568434451718460137671774052988137496348943138534821526892334393817047401387351832925677421989599489696659313746897212589740854288390815744000000000000000000000 : Int) = (11551823878673381957103708348949364202645036728220708083347843634930950040176933926150767161160649260007137514515178977754814349731723179816897208554935989658310468173125052851 : Int) * 69016318240818521109267236451360573193181493860892633715894004322890173826564293311042959571438355618751284401662745081642365714664915885001060263036880095805440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082E0LogY) * q11EdgeS001G000082E0LogP6) / ((1 : Rat) - (q11EdgeS001G000082E0LogY ^ 2))))) + ((q11EdgeS001G000082E0LogUp - q11EdgeS001G000082E0LogDown) / q11EdgeS001G000082E0LogDown)) + ((q11EdgeS001G000082E0LogK : Rat) * L2.hi)) = N3.frac (11551823878673381957103708348949364202645036728220708083347843634930950040176933926150767161160649260007137514515178977754814349731723179816897208554935989658310468173125052851) (6581909011918880568434451718460137671774052988137496348943138534821526892334393817047401387351832925677421989599489696659313746897212589740854288390815744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6581909011918880568434451718460137671774052988137496348943138534821526892334393817047401387351832925677421989599489696659313746897212589740854288390815744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929738720512 : Int) * 6581909011918880568434451718460137671774052988137496348943138534821526892334393817047401387351832925677421989599489696659313746897212589740854288390815744000000000000000000000 ≤ (11551823877369547346084763270263306196324475487676338039203901762111829842639607436581565213439872163862335406491815403034883087513195313281764586596433912983563651462737761869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1512065519920769637319090439599441235479346983306490001917090139035999765255289940350945214885904912281972852722683356086405879673121013155734022861870225101119962007254073344 rfl
  have hInt115 : (11551823877369547346084763270263306196324475487676338039203901762111829842639607436581565213439872163862335406491815403034883087513195313281764586596433912983563651462737761869 : Int) * 1099511627776 < ((1929738720512 : Int)+1) * 6581909011918880568434451718460137671774052988137496348943138534821526892334393817047401387351832925677421989599489696659313746897212589740854288390815744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5069843491998110931115361278860696436294706004831006347026048395785527127079103876696456172465928013395449136876806340572907867224091576585120265528945518898880037992745926655 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082E0LogY) * q11EdgeS001G000082E0LogP6) / ((1 : Rat) - (q11EdgeS001G000082E0LogY ^ 2))))) + ((q11EdgeS001G000082E0LogK : Rat) * L2.lo))) = N3.frac (1929738720512) 1099511627776 := root129_rdn_cert (1929738720512 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6581909011918880568434451718460137671774052988137496348943138534821526892334393817047401387351832925677421989599489696659313746897212589740854288390815744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929738720731 : Int)-1) * 6581909011918880568434451718460137671774052988137496348943138534821526892334393817047401387351832925677421989599489696659313746897212589740854288390815744000000000000000000000 < (11551823878673381957103708348949364202645036728220708083347843634930950040176933926150767161160649260007137514515178977754814349731723179816897208554935989658310468173125052851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237216433732895159060657621567014837569991158530790964789707958407652301754556359758720890016147108768652999011754917079872616540922711280958600991271787013367837009039589375 rfl
  have hInt119 : (11551823878673381957103708348949364202645036728220708083347843634930950040176933926150767161160649260007137514515178977754814349731723179816897208554935989658310468173125052851 : Int) * 1099511627776 ≤ (1929738720731 : Int) * 6581909011918880568434451718460137671774052988137496348943138534821526892334393817047401387351832925677421989599489696659313746897212589740854288390815744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6344692578185985409373794096893122834204061829606705384153430576413874590579837457288680497335685816908768990587734779579441130356289878459895687399543956986632162990960410624 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082E0LogY) * q11EdgeS001G000082E0LogP6) / ((1 : Rat) - (q11EdgeS001G000082E0LogY ^ 2))))) + ((q11EdgeS001G000082E0LogUp - q11EdgeS001G000082E0LogDown) / q11EdgeS001G000082E0LogDown)) + ((q11EdgeS001G000082E0LogK : Rat) * L2.hi))) = N3.frac (1929738720731) 1099511627776 := root129_rup_cert (1929738720731 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G000082E0LogPositive.lo = N3.frac (7538041877) (4294967296) := rfl
  have hBridge122 : q11EdgeS001G000082E0LogPositive.hi = N3.frac (1929738720731) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929738720512 : Int) * 4294967296 = (7538041877 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082E0LogY) * q11EdgeS001G000082E0LogP6) / ((1 : Rat) - (q11EdgeS001G000082E0LogY ^ 2))))) + ((q11EdgeS001G000082E0LogK : Rat) * L2.lo))) = q11EdgeS001G000082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929738720731 : Int) * 1099511627776 = (1929738720731 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G000082E0LogY * q11EdgeS001G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082E0LogY) * q11EdgeS001G000082E0LogP6) / ((1 : Rat) - (q11EdgeS001G000082E0LogY ^ 2))))) + ((q11EdgeS001G000082E0LogUp - q11EdgeS001G000082E0LogDown) / q11EdgeS001G000082E0LogDown)) + ((q11EdgeS001G000082E0LogK : Rat) * L2.hi))) = q11EdgeS001G000082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G000082E0LogValue : QI := ⟨((7538041877 : Rat) / 4294967296), ((1929738720731 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082E0LogValue_exact : logI q11EdgeS001G000082E0LogArgument = q11EdgeS001G000082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082E0LogArgument q11EdgeS001G000082E0LogK q11EdgeS001G000082E0LogPositive q11EdgeS001G000082E0LogValue q11EdgeS001G000082E0LogK_exact q11EdgeS001G000082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082E0LogArgument = N3.frac (9054884981092038261713015298245739778716481) (1565518762650691635176125496485812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt7 : (0 : Int) * 1565518762650691635176125496485812025000000 < (9054884981092038261713015298245739778716481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9054884981092038261713015298245739778716480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082E0LogPositive.lo = N3.frac (7538041877) (4294967296) := rfl
  have hBridge10 : q11EdgeS001G000082E0LogPositive.hi = N3.frac (1929738720731) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G000082E0LogValue.lo = N3.frac (7538041877) (4294967296) := rfl
  have hBridge12 : q11EdgeS001G000082E0LogValue.hi = N3.frac (1929738720731) (1099511627776) := rfl
  have hInt13 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7538041877 : Int) * 4294967296 = (7538041877 : Int) * 4294967296 := rfl
  have hBridge16 : q11EdgeS001G000082E0LogPositive.lo = q11EdgeS001G000082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1929738720731 : Int) * 1099511627776 = (1929738720731 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G000082E0LogPositive.hi = q11EdgeS001G000082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082E0AtanMagnitude : Rat := ((3007818720256179521441 : Rat) / 88946765925000000000)
def q11EdgeS001G000082E0AtanReduced : Rat := ((88946765925000000000 : Rat) / 3007818720256179521441)
def q11EdgeS001G000082E0AtanRatio : Rat := ((88946765925000000000 : Rat) / 3007818720256179521441)
def q11EdgeS001G000082E0AtanDown : Rat := ((32514593625 : Rat) / 1099511627776)
def q11EdgeS001G000082E0AtanUp : Rat := ((16257296813 : Rat) / 549755813888)
def q11EdgeS001G000082E0AtanIndex : Nat := 0
theorem q11EdgeS001G000082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082E0AtanArgument = q11EdgeS001G000082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082E0AtanArgument = N3.frac (3007818720256179521441) (88946765925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (0 : Int) * 88946765925000000000 ≤ (3007818720256179521441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007818720256179521441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082E0AtanMagnitude = N3.frac (3007818720256179521441) (88946765925000000000) := rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007818720256179521441 : Int) * 88946765925000000000 = (3007818720256179521441 : Int) * 88946765925000000000 := rfl
  have hBridge11 : q11EdgeS001G000082E0AtanArgument = q11EdgeS001G000082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082E0AtanMagnitude = q11EdgeS001G000082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G000082E0AtanMagnitude = N3.frac (3007818720256179521441) (88946765925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (1 : Int) * 88946765925000000000 < (3007818720256179521441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2918871954331179521440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007818720256179521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007818720256179521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 88946765925000000000 * (3007818720256179521441 : Int) = (88946765925000000000 : Int) * 1 * (3007818720256179521441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082E0AtanMagnitude) = N3.frac (88946765925000000000) (3007818720256179521441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082E0AtanReduced = N3.frac (88946765925000000000) (3007818720256179521441) := rfl
  have hInt14 : (3007818720256179521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007818720256179521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (88946765925000000000 : Int) * 3007818720256179521441 = (88946765925000000000 : Int) * 3007818720256179521441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082E0AtanMagnitude) = q11EdgeS001G000082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082E0AtanIndex_exact : atIdx q11EdgeS001G000082E0AtanReduced = q11EdgeS001G000082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G000082E0AtanReduced = N3.frac (88946765925000000000) (3007818720256179521441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007818720256179521441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007818720256179521440 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (88946765925000000000 : Int) * 8 < (1 : Int) * 3007818720256179521441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296244592856179521440 rfl
  have hBridge13 : q11EdgeS001G000082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082E0AtanIndex]
theorem q11EdgeS001G000082E0AtanRatio_exact : (q11EdgeS001G000082E0AtanReduced - (q11EdgeS001G000082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082E0AtanReduced * ((q11EdgeS001G000082E0AtanIndex : Rat) / 4)) = q11EdgeS001G000082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G000082E0AtanReduced = N3.frac (88946765925000000000) (3007818720256179521441) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007818720256179521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007818720256179521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((88946765925000000000 : Int) * 1 - (0 : Int) * 3007818720256179521441) * (3007818720256179521441 : Int) = (88946765925000000000 : Int) * 3007818720256179521441 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082E0AtanReduced - ((q11EdgeS001G000082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (88946765925000000000) (3007818720256179521441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007818720256179521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88946765925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007818720256179521441 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082E0AtanReduced * ((q11EdgeS001G000082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082E0AtanReduced * ((q11EdgeS001G000082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007818720256179521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007818720256179521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (88946765925000000000 : Int) * 1 * (3007818720256179521441 : Int) = (88946765925000000000 : Int) * 3007818720256179521441 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082E0AtanReduced - ((q11EdgeS001G000082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082E0AtanReduced * ((q11EdgeS001G000082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (88946765925000000000) (3007818720256179521441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082E0AtanRatio = N3.frac (88946765925000000000) (3007818720256179521441) := rfl
  have hInt35 : (3007818720256179521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007818720256179521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (88946765925000000000 : Int) * 3007818720256179521441 = (88946765925000000000 : Int) * 3007818720256179521441 := rfl
  have hBridge38 : ((q11EdgeS001G000082E0AtanReduced - ((q11EdgeS001G000082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082E0AtanReduced * ((q11EdgeS001G000082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082E0AtanDown_exact : rdn q11EdgeS001G000082E0AtanRatio = q11EdgeS001G000082E0AtanDown := by
  have hBridge1 : q11EdgeS001G000082E0AtanRatio = N3.frac (88946765925000000000) (3007818720256179521441) := rfl
  have hInt2 : 0 < (3007818720256179521441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32514593625 : Int) * 3007818720256179521441 ≤ (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810367298098910586375 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 < ((32514593625 : Int)+1) * 3007818720256179521441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2197451422157268935065 rfl
  have hBridge5 : (rdn q11EdgeS001G000082E0AtanRatio) = N3.frac (32514593625) 1099511627776 := root129_rdn_cert (32514593625 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32514593625 : Int) * 1099511627776 = (32514593625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082E0AtanRatio) = q11EdgeS001G000082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082E0AtanUp_exact : rup q11EdgeS001G000082E0AtanRatio = q11EdgeS001G000082E0AtanUp := by
  have hBridge1 : q11EdgeS001G000082E0AtanRatio = N3.frac (88946765925000000000) (3007818720256179521441) := rfl
  have hInt2 : 0 < (3007818720256179521441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32514593626 : Int)-1) * 3007818720256179521441 < (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810367298098910586374 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 ≤ (32514593626 : Int) * 3007818720256179521441 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2197451422157268935066 rfl
  have hBridge5 : (rup q11EdgeS001G000082E0AtanRatio) = N3.frac (32514593626) 1099511627776 := root129_rup_cert (32514593626 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082E0AtanUp = N3.frac (16257296813) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32514593626 : Int) * 549755813888 = (16257296813 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082E0AtanRatio) = q11EdgeS001G000082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082E0AtanH0 : Rat := ((198775311489712902381092865581321558097718865080433661995650268012008884158914411171935772086195882163436336492854929505577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G000082E0AtanH1 : Rat := ((164384758256912598246506750599412805490697752780166311058126693064310211526919421200168936939019477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G000082E0AtanH2 : Rat := ((135962301369393863753304248686838311237748390759097428745757876075616800877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G000082E0AtanH3 : Rat := ((16065591193307800866561623729256146219454408707111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G000082E0AtanH4 : Rat := ((13288669226573530906002311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G000082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082E0AtanP1 : Rat := ((1057198798598890640625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G000082E0AtanP2 : Rat := ((1117669299758937735163069936928222900390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G000082E0AtanP3 : Rat := ((1181598640936012346310765249591750605937664237926486968994140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G000082E0AtanP4 : Rat := ((1249184663623634214464698540043532286975061835368707700251214940309584140777587890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G000082E0AtanP5 : Rat := ((1320636525611065419380236938557809151558399695061837793501882370616754690546506685205735266208648681640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G000082E0AtanP6 : Rat := ((1396175348261831431724137584999930079138115070796239161436550938093602372588690723678338726200701406938605941832065582275390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G000082E0AtanH6_exact : hsum (-q11EdgeS001G000082E0AtanDown ^ 2) 6 0 = q11EdgeS001G000082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32514593625 : Int) * (32514593625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0AtanDown ^ 2) = (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) := pow_two q11EdgeS001G000082E0AtanDown
  have hBridge8 : (q11EdgeS001G000082E0AtanDown ^ 2) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E0AtanDown ^ 2)) = N3.frac (-1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082E0AtanH5_exact : hsum (-q11EdgeS001G000082E0AtanDown ^ 2) 5 1 = q11EdgeS001G000082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32514593625 : Int) * (32514593625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0AtanDown ^ 2) = (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) := pow_two q11EdgeS001G000082E0AtanDown
  have hBridge8 : (q11EdgeS001G000082E0AtanDown ^ 2) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E0AtanDown ^ 2)) = N3.frac (-1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1057198798598890640625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH6)) = q11EdgeS001G000082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082E0AtanDown ^ 2) 5 0 q11EdgeS001G000082E0AtanH6 q11EdgeS001G000082E0AtanH5 q11EdgeS001G000082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_32e75fde1c5531f7 : q11EdgeS001G000082E0AtanH4 = N3.frac (13288669226573530906002311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanH4_exact : hsum (-q11EdgeS001G000082E0AtanDown ^ 2) 4 2 = q11EdgeS001G000082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32514593625 : Int) * (32514593625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0AtanDown ^ 2) = (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) := pow_two q11EdgeS001G000082E0AtanDown
  have hBridge8 : (q11EdgeS001G000082E0AtanDown ^ 2) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E0AtanDown ^ 2)) = N3.frac (-1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E0AtanH4 = N3.frac (13288669226573530906002311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_32e75fde1c5531f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1057198798598890640625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1057198798598890640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH5) = N3.frac (-1057198798598890640625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1057198798598890640625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288669226573530906002311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH5)) = N3.frac (13288669226573530906002311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288669226573530906002311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288669226573530906002311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH5)) = q11EdgeS001G000082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082E0AtanDown ^ 2) 4 1 q11EdgeS001G000082E0AtanH5 q11EdgeS001G000082E0AtanH4 q11EdgeS001G000082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3ba1dfb94acb3565 : q11EdgeS001G000082E0AtanH3 = N3.frac (16065591193307800866561623729256146219454408707111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanH3_exact : hsum (-q11EdgeS001G000082E0AtanDown ^ 2) 3 3 = q11EdgeS001G000082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32514593625 : Int) * (32514593625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0AtanDown ^ 2) = (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) := pow_two q11EdgeS001G000082E0AtanDown
  have hBridge8 : (q11EdgeS001G000082E0AtanDown ^ 2) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E0AtanDown ^ 2)) = N3.frac (-1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E0AtanH3 = N3.frac (16065591193307800866561623729256146219454408707111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ba1dfb94acb3565
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082E0AtanH4 = N3.frac (13288669226573530906002311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_32e75fde1c5531f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1057198798598890640625 : Int) * (13288669226573530906002311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1560973904590176239844204374709570965835609375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH4) = N3.frac (-1560973904590176239844204374709570965835609375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1560973904590176239844204374709570965835609375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16065591193307800866561623729256146219454408707111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH4)) = N3.frac (16065591193307800866561623729256146219454408707111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16065591193307800866561623729256146219454408707111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16065591193307800866561623729256146219454408707111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH4)) = q11EdgeS001G000082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082E0AtanDown ^ 2) 3 2 q11EdgeS001G000082E0AtanH4 q11EdgeS001G000082E0AtanH3 q11EdgeS001G000082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ea4a4e36ff52d53b : q11EdgeS001G000082E0AtanH2 = N3.frac (135962301369393863753304248686838311237748390759097428745757876075616800877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanH2_exact : hsum (-q11EdgeS001G000082E0AtanDown ^ 2) 2 4 = q11EdgeS001G000082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32514593625 : Int) * (32514593625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0AtanDown ^ 2) = (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) := pow_two q11EdgeS001G000082E0AtanDown
  have hBridge8 : (q11EdgeS001G000082E0AtanDown ^ 2) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E0AtanDown ^ 2)) = N3.frac (-1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E0AtanH2 = N3.frac (135962301369393863753304248686838311237748390759097428745757876075616800877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ea4a4e36ff52d53b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082E0AtanH3 = N3.frac (16065591193307800866561623729256146219454408707111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ba1dfb94acb3565
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1057198798598890640625 : Int) * (16065591193307800866561623729256146219454408707111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-16984523708345924921931774073282896193573860065046205921160284782984375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH3) = N3.frac (-16984523708345924921931774073282896193573860065046205921160284782984375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-16984523708345924921931774073282896193573860065046205921160284782984375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135962301369393863753304248686838311237748390759097428745757876075616800877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH3)) = N3.frac (135962301369393863753304248686838311237748390759097428745757876075616800877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135962301369393863753304248686838311237748390759097428745757876075616800877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135962301369393863753304248686838311237748390759097428745757876075616800877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH3)) = q11EdgeS001G000082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082E0AtanDown ^ 2) 2 3 q11EdgeS001G000082E0AtanH3 q11EdgeS001G000082E0AtanH2 q11EdgeS001G000082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb025ef76f906063 : q11EdgeS001G000082E0AtanH1 = N3.frac (164384758256912598246506750599412805490697752780166311058126693064310211526919421200168936939019477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanH1_exact : hsum (-q11EdgeS001G000082E0AtanDown ^ 2) 1 5 = q11EdgeS001G000082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32514593625 : Int) * (32514593625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0AtanDown ^ 2) = (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) := pow_two q11EdgeS001G000082E0AtanDown
  have hBridge8 : (q11EdgeS001G000082E0AtanDown ^ 2) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E0AtanDown ^ 2)) = N3.frac (-1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E0AtanH1 = N3.frac (164384758256912598246506750599412805490697752780166311058126693064310211526919421200168936939019477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb025ef76f906063
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082E0AtanH2 = N3.frac (135962301369393863753304248686838311237748390759097428745757876075616800877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ea4a4e36ff52d53b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1057198798598890640625 : Int) * (135962301369393863753304248686838311237748390759097428745757876075616800877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-28747836332492699303306925214235777903498480431984075931836912666902452729967050533047918365625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH2) = N3.frac (-28747836332492699303306925214235777903498480431984075931836912666902452729967050533047918365625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-28747836332492699303306925214235777903498480431984075931836912666902452729967050533047918365625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164384758256912598246506750599412805490697752780166311058126693064310211526919421200168936939019477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH2)) = N3.frac (164384758256912598246506750599412805490697752780166311058126693064310211526919421200168936939019477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164384758256912598246506750599412805490697752780166311058126693064310211526919421200168936939019477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164384758256912598246506750599412805490697752780166311058126693064310211526919421200168936939019477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH2)) = q11EdgeS001G000082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082E0AtanDown ^ 2) 1 4 q11EdgeS001G000082E0AtanH2 q11EdgeS001G000082E0AtanH1 q11EdgeS001G000082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4a22a85dd153ca64 : q11EdgeS001G000082E0AtanH0 = N3.frac (198775311489712902381092865581321558097718865080433661995650268012008884158914411171935772086195882163436336492854929505577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanH0_exact : hsum (-q11EdgeS001G000082E0AtanDown ^ 2) 0 6 = q11EdgeS001G000082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32514593625 : Int) * (32514593625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E0AtanDown ^ 2) = (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) := pow_two q11EdgeS001G000082E0AtanDown
  have hBridge8 : (q11EdgeS001G000082E0AtanDown ^ 2) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E0AtanDown ^ 2)) = N3.frac (-1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E0AtanH0 = N3.frac (198775311489712902381092865581321558097718865080433661995650268012008884158914411171935772086195882163436336492854929505577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a22a85dd153ca64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082E0AtanH1 = N3.frac (164384758256912598246506750599412805490697752780166311058126693064310211526919421200168936939019477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb025ef76f906063
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1057198798598890640625 : Int) * (164384758256912598246506750599412805490697752780166311058126693064310211526919421200168936939019477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-57929122979059022412910662910356225668480967416548492310502441620982736382360814546920116374730857128207749046627484375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH1) = N3.frac (-57929122979059022412910662910356225668480967416548492310502441620982736382360814546920116374730857128207749046627484375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-57929122979059022412910662910356225668480967416548492310502441620982736382360814546920116374730857128207749046627484375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198775311489712902381092865581321558097718865080433661995650268012008884158914411171935772086195882163436336492854929505577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH1)) = N3.frac (198775311489712902381092865581321558097718865080433661995650268012008884158914411171935772086195882163436336492854929505577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198775311489712902381092865581321558097718865080433661995650268012008884158914411171935772086195882163436336492854929505577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198775311489712902381092865581321558097718865080433661995650268012008884158914411171935772086195882163436336492854929505577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082E0AtanDown ^ 2)) * q11EdgeS001G000082E0AtanH1)) = q11EdgeS001G000082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082E0AtanDown ^ 2) 0 5 q11EdgeS001G000082E0AtanH1 q11EdgeS001G000082E0AtanH0 q11EdgeS001G000082E0AtanH1_exact hBridge33
theorem q11EdgeS001G000082E0AtanP0_exact : (q11EdgeS001G000082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G000082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_98bcd9b97f0aa6e4 : q11EdgeS001G000082E0AtanP1 = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanP1_exact : (q11EdgeS001G000082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G000082E0AtanP1 = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98bcd9b97f0aa6e4
  have hBridge2 : q11EdgeS001G000082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32514593625 : Int) * (32514593625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E0AtanDown ^ 2) = (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) := pow_two q11EdgeS001G000082E0AtanDown
  have hBridge10 : (q11EdgeS001G000082E0AtanDown ^ 2) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1057198798598890640625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E0AtanP0 * (q11EdgeS001G000082E0AtanDown ^ 2)) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1057198798598890640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1057198798598890640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082E0AtanP0 * (q11EdgeS001G000082E0AtanDown ^ 2)) = q11EdgeS001G000082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E0AtanDown ^ 2) 0 q11EdgeS001G000082E0AtanP0 q11EdgeS001G000082E0AtanP1 q11EdgeS001G000082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1d175b565d689e80 : q11EdgeS001G000082E0AtanP2 = N3.frac (1117669299758937735163069936928222900390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanP2_exact : (q11EdgeS001G000082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G000082E0AtanP2 = N3.frac (1117669299758937735163069936928222900390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d175b565d689e80
  have hBridge2 : q11EdgeS001G000082E0AtanP1 = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98bcd9b97f0aa6e4
  have hBridge3 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32514593625 : Int) * (32514593625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E0AtanDown ^ 2) = (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) := pow_two q11EdgeS001G000082E0AtanDown
  have hBridge10 : (q11EdgeS001G000082E0AtanDown ^ 2) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1057198798598890640625 : Int) * (1057198798598890640625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1117669299758937735163069936928222900390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E0AtanP1 * (q11EdgeS001G000082E0AtanDown ^ 2)) = N3.frac (1117669299758937735163069936928222900390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1117669299758937735163069936928222900390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1117669299758937735163069936928222900390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082E0AtanP1 * (q11EdgeS001G000082E0AtanDown ^ 2)) = q11EdgeS001G000082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E0AtanDown ^ 2) 1 q11EdgeS001G000082E0AtanP1 q11EdgeS001G000082E0AtanP2 q11EdgeS001G000082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c90866ad5df34985 : q11EdgeS001G000082E0AtanP3 = N3.frac (1181598640936012346310765249591750605937664237926486968994140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanP3_exact : (q11EdgeS001G000082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G000082E0AtanP3 = N3.frac (1181598640936012346310765249591750605937664237926486968994140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c90866ad5df34985
  have hBridge2 : q11EdgeS001G000082E0AtanP2 = N3.frac (1117669299758937735163069936928222900390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d175b565d689e80
  have hBridge3 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32514593625 : Int) * (32514593625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E0AtanDown ^ 2) = (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) := pow_two q11EdgeS001G000082E0AtanDown
  have hBridge10 : (q11EdgeS001G000082E0AtanDown ^ 2) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1117669299758937735163069936928222900390625 : Int) * (1057198798598890640625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1181598640936012346310765249591750605937664237926486968994140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E0AtanP2 * (q11EdgeS001G000082E0AtanDown ^ 2)) = N3.frac (1181598640936012346310765249591750605937664237926486968994140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1181598640936012346310765249591750605937664237926486968994140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1181598640936012346310765249591750605937664237926486968994140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082E0AtanP2 * (q11EdgeS001G000082E0AtanDown ^ 2)) = q11EdgeS001G000082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E0AtanDown ^ 2) 2 q11EdgeS001G000082E0AtanP2 q11EdgeS001G000082E0AtanP3 q11EdgeS001G000082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9c9db33291706fcf : q11EdgeS001G000082E0AtanP4 = N3.frac (1249184663623634214464698540043532286975061835368707700251214940309584140777587890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanP4_exact : (q11EdgeS001G000082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G000082E0AtanP4 = N3.frac (1249184663623634214464698540043532286975061835368707700251214940309584140777587890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c9db33291706fcf
  have hBridge2 : q11EdgeS001G000082E0AtanP3 = N3.frac (1181598640936012346310765249591750605937664237926486968994140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c90866ad5df34985
  have hBridge3 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32514593625 : Int) * (32514593625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E0AtanDown ^ 2) = (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) := pow_two q11EdgeS001G000082E0AtanDown
  have hBridge10 : (q11EdgeS001G000082E0AtanDown ^ 2) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1181598640936012346310765249591750605937664237926486968994140625 : Int) * (1057198798598890640625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1249184663623634214464698540043532286975061835368707700251214940309584140777587890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E0AtanP3 * (q11EdgeS001G000082E0AtanDown ^ 2)) = N3.frac (1249184663623634214464698540043532286975061835368707700251214940309584140777587890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1249184663623634214464698540043532286975061835368707700251214940309584140777587890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1249184663623634214464698540043532286975061835368707700251214940309584140777587890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082E0AtanP3 * (q11EdgeS001G000082E0AtanDown ^ 2)) = q11EdgeS001G000082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E0AtanDown ^ 2) 3 q11EdgeS001G000082E0AtanP3 q11EdgeS001G000082E0AtanP4 q11EdgeS001G000082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_05cf17e183641c0f : q11EdgeS001G000082E0AtanP5 = N3.frac (1320636525611065419380236938557809151558399695061837793501882370616754690546506685205735266208648681640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanP5_exact : (q11EdgeS001G000082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G000082E0AtanP5 = N3.frac (1320636525611065419380236938557809151558399695061837793501882370616754690546506685205735266208648681640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05cf17e183641c0f
  have hBridge2 : q11EdgeS001G000082E0AtanP4 = N3.frac (1249184663623634214464698540043532286975061835368707700251214940309584140777587890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c9db33291706fcf
  have hBridge3 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32514593625 : Int) * (32514593625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E0AtanDown ^ 2) = (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) := pow_two q11EdgeS001G000082E0AtanDown
  have hBridge10 : (q11EdgeS001G000082E0AtanDown ^ 2) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1249184663623634214464698540043532286975061835368707700251214940309584140777587890625 : Int) * (1057198798598890640625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1320636525611065419380236938557809151558399695061837793501882370616754690546506685205735266208648681640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E0AtanP4 * (q11EdgeS001G000082E0AtanDown ^ 2)) = N3.frac (1320636525611065419380236938557809151558399695061837793501882370616754690546506685205735266208648681640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1320636525611065419380236938557809151558399695061837793501882370616754690546506685205735266208648681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1320636525611065419380236938557809151558399695061837793501882370616754690546506685205735266208648681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082E0AtanP4 * (q11EdgeS001G000082E0AtanDown ^ 2)) = q11EdgeS001G000082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E0AtanDown ^ 2) 4 q11EdgeS001G000082E0AtanP4 q11EdgeS001G000082E0AtanP5 q11EdgeS001G000082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9ec1c19549b63d6d : q11EdgeS001G000082E0AtanP6 = N3.frac (1396175348261831431724137584999930079138115070796239161436550938093602372588690723678338726200701406938605941832065582275390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanP6_exact : (q11EdgeS001G000082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G000082E0AtanP6 = N3.frac (1396175348261831431724137584999930079138115070796239161436550938093602372588690723678338726200701406938605941832065582275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ec1c19549b63d6d
  have hBridge2 : q11EdgeS001G000082E0AtanP5 = N3.frac (1320636525611065419380236938557809151558399695061837793501882370616754690546506685205735266208648681640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05cf17e183641c0f
  have hBridge3 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32514593625 : Int) * (32514593625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1057198798598890640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E0AtanDown ^ 2) = (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanDown) := pow_two q11EdgeS001G000082E0AtanDown
  have hBridge10 : (q11EdgeS001G000082E0AtanDown ^ 2) = N3.frac (1057198798598890640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1320636525611065419380236938557809151558399695061837793501882370616754690546506685205735266208648681640625 : Int) * (1057198798598890640625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1396175348261831431724137584999930079138115070796239161436550938093602372588690723678338726200701406938605941832065582275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E0AtanP5 * (q11EdgeS001G000082E0AtanDown ^ 2)) = N3.frac (1396175348261831431724137584999930079138115070796239161436550938093602372588690723678338726200701406938605941832065582275390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1396175348261831431724137584999930079138115070796239161436550938093602372588690723678338726200701406938605941832065582275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1396175348261831431724137584999930079138115070796239161436550938093602372588690723678338726200701406938605941832065582275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082E0AtanP5 * (q11EdgeS001G000082E0AtanDown ^ 2)) = q11EdgeS001G000082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E0AtanDown ^ 2) 5 q11EdgeS001G000082E0AtanP5 q11EdgeS001G000082E0AtanP6 q11EdgeS001G000082E0AtanP5_exact hBridge19
def q11EdgeS001G000082E0AtanSeries : QI := ⟨((101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875 : Rat) / (1001 * 2 ^ 520)), ((101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G000082E0AtanShifted : QI := ⟨((101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875 : Rat) / (1001 * 2 ^ 520)), ((101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G000082E0AtanPositive : QI := ⟨((505010298513983873492112560523127766883470353873416044546662216409467178742521211860625668449115364363746377597494520176559251169022851413003172686964701250020013241090874923 : Rat) / (95462799072265625 * 2 ^ 520)), ((505010298514281884349030557862004317529325547516075634608061604039360912951248796371726839299790933600014358811455523721663820536171083332559408764855325417802507452840763861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G000082E0AtanValue : QI := ⟨((1694603705525 : Rat) / 1099511627776), ((1694603705527 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0f4e9844ee3a7b9a : q11EdgeS001G000082E0AtanSeries.lo = N3.frac (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1cb5ece63f94a195 : q11EdgeS001G000082E0AtanSeries.hi = N3.frac (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanSeries_exact : atser q11EdgeS001G000082E0AtanRatio = q11EdgeS001G000082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082E0AtanRatio q11EdgeS001G000082E0AtanDown q11EdgeS001G000082E0AtanUp q11EdgeS001G000082E0AtanH0 q11EdgeS001G000082E0AtanP6 q11EdgeS001G000082E0AtanSeries
    q11EdgeS001G000082E0AtanDown_exact q11EdgeS001G000082E0AtanUp_exact q11EdgeS001G000082E0AtanH0_exact q11EdgeS001G000082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082E0AtanDown = N3.frac (32514593625) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082E0AtanUp = N3.frac (16257296813) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G000082E0AtanH0 = N3.frac (198775311489712902381092865581321558097718865080433661995650268012008884158914411171935772086195882163436336492854929505577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a22a85dd153ca64
  have hBridge7 : q11EdgeS001G000082E0AtanP6 = N3.frac (1396175348261831431724137584999930079138115070796239161436550938093602372588690723678338726200701406938605941832065582275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ec1c19549b63d6d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32514593625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32514593625 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (32514593625 : Int) * (198775311489712902381092865581321558097718865080433661995650268012008884158914411171935772086195882163436336492854929505577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (6463098475770808388840529407763419851999156937586503458559174982032805488316802000411651633983277580692518314623935748951858326146625 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanH0) = N3.frac (6463098475770808388840529407763419851999156937586503458559174982032805488316802000411651633983277580692518314623935748951858326146625) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32514593625 : Int) * (1396175348261831431724137584999930079138115070796239161436550938093602372588690723678338726200701406938605941832065582275390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (45396074077976299100762266679861622176589901775427821512420224973726013357057118151208348897515946436574527522680000402033329010009765625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanP6) = N3.frac (45396074077976299100762266679861622176589901775427821512420224973726013357057118151208348897515946436574527522680000402033329010009765625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (45396074077976299100762266679861622176589901775427821512420224973726013357057118151208348897515946436574527522680000402033329010009765625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (45396074077976299100762266679861622176589901775427821512420224973726013357057118151208348897515946436574527522680000402033329010009765625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanP6) / (13 : Rat)) = N3.frac (45396074077976299100762266679861622176589901775427821512420224973726013357057118151208348897515946436574527522680000402033329010009765625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((6463098475770808388840529407763419851999156937586503458559174982032805488316802000411651633983277580692518314623935748951858326146625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (45396074077976299100762266679861622176589901775427821512420224973726013357057118151208348897515946436574527522680000402033329010009765625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanH0) - ((q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanP6) / (13 : Rat))) = N3.frac (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((6463098475770808388840529407763419851999156937586503458559174982032805488316802000411651633983277580692518314623935748951858326146625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (45396074077976299100762266679861622176589901775427821512420224973726013357057118151208348897515946436574527522680000402033329010009765625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (101574286086926705913220722908192153268789374318786590518858948423159020838097495984372003242898557109479259179614830316345207283478389182510494349285449681125 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanH0) + ((q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanP6) / (13 : Rat))) = N3.frac (101574286086926705913220722908192153268789374318786590518858948423159020838097495984372003242898557109479259179614830316345207283478389182510494349285449681125) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16257296813 : Int) * 1099511627776 - (32514593625 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G000082E0AtanUp - q11EdgeS001G000082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((101574286086926705913220722908192153268789374318786590518858948423159020838097495984372003242898557109479259179614830316345207283478389182510494349285449681125 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanH0) + ((q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G000082E0AtanUp - q11EdgeS001G000082E0AtanDown)) = N3.frac (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082E0AtanSeries.lo = N3.frac (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f4e9844ee3a7b9a
  have hBridge52 : q11EdgeS001G000082E0AtanSeries.hi = N3.frac (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cb5ece63f94a195
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanH0) - ((q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanP6) / (13 : Rat))) = q11EdgeS001G000082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanH0) + ((q11EdgeS001G000082E0AtanDown * q11EdgeS001G000082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G000082E0AtanUp - q11EdgeS001G000082E0AtanDown)) = q11EdgeS001G000082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c75d771e1dc14dd : q11EdgeS001G000082E0AtanShifted.lo = N3.frac (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b8f2cae1d4f834a : q11EdgeS001G000082E0AtanShifted.hi = N3.frac (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanShifted_exact : atanS q11EdgeS001G000082E0AtanReduced = q11EdgeS001G000082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082E0AtanReduced q11EdgeS001G000082E0AtanRatio q11EdgeS001G000082E0AtanIndex q11EdgeS001G000082E0AtanSeries q11EdgeS001G000082E0AtanShifted
    q11EdgeS001G000082E0AtanIndex_exact q11EdgeS001G000082E0AtanRatio_exact q11EdgeS001G000082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082E0AtanSeries.lo = N3.frac (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f4e9844ee3a7b9a
  have hBridge5 : q11EdgeS001G000082E0AtanSeries.hi = N3.frac (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cb5ece63f94a195
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082E0AtanSeries.lo) = N3.frac (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082E0AtanSeries.hi) = N3.frac (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082E0AtanShifted.lo = N3.frac (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c75d771e1dc14dd
  have hBridge17 : q11EdgeS001G000082E0AtanShifted.hi = N3.frac (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b8f2cae1d4f834a
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082E0AtanSeries.lo) = q11EdgeS001G000082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082E0AtanSeries.hi) = q11EdgeS001G000082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d0340cf81f872374 : q11EdgeS001G000082E0AtanPositive.lo = N3.frac (505010298513983873492112560523127766883470353873416044546662216409467178742521211860625668449115364363746377597494520176559251169022851413003172686964701250020013241090874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5ccfeb0a41dee1e : q11EdgeS001G000082E0AtanPositive.hi = N3.frac (505010298514281884349030557862004317529325547516075634608061604039360912951248796371726839299790933600014358811455523721663820536171083332559408764855325417802507452840763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E0AtanPositive_exact : atanP q11EdgeS001G000082E0AtanMagnitude = q11EdgeS001G000082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082E0AtanMagnitude q11EdgeS001G000082E0AtanReduced q11EdgeS001G000082E0AtanShifted q11EdgeS001G000082E0AtanPositive
    q11EdgeS001G000082E0AtanReduced_exact q11EdgeS001G000082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082E0AtanMagnitude = N3.frac (3007818720256179521441) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (1 : Int) * 88946765925000000000 < (3007818720256179521441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2918871954331179521440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082E0AtanShifted.lo = N3.frac (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c75d771e1dc14dd
  have hBridge24 : q11EdgeS001G000082E0AtanShifted.hi = N3.frac (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b8f2cae1d4f834a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (101574286090051576212087031131805132095812333790840937259666584545169036954682493094930588628638983518645814642745817074397735312996732606165461922877046147301 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505010298513983873492112560523127766883470353873416044546662216409467178742521211860625668449115364363746377597494520176559251169022851413003172686964701250020013241090874923 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082E0AtanShifted.hi) = N3.frac (505010298513983873492112560523127766883470353873416044546662216409467178742521211860625668449115364363746377597494520176559251169022851413003172686964701250020013241090874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (101574286086926705906229727500183803207271985250087900703664103549743136325184781338418197185911760914193173449397374565112730044985669120597361681743945774875 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505010298514281884349030557862004317529325547516075634608061604039360912951248796371726839299790933600014358811455523721663820536171083332559408764855325417802507452840763861 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082E0AtanShifted.lo) = N3.frac (505010298514281884349030557862004317529325547516075634608061604039360912951248796371726839299790933600014358811455523721663820536171083332559408764855325417802507452840763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082E0AtanPositive.lo = N3.frac (505010298513983873492112560523127766883470353873416044546662216409467178742521211860625668449115364363746377597494520176559251169022851413003172686964701250020013241090874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0340cf81f872374
  have hBridge46 : q11EdgeS001G000082E0AtanPositive.hi = N3.frac (505010298514281884349030557862004317529325547516075634608061604039360912951248796371726839299790933600014358811455523721663820536171083332559408764855325417802507452840763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5ccfeb0a41dee1e
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (505010298513983873492112560523127766883470353873416044546662216409467178742521211860625668449115364363746377597494520176559251169022851413003172686964701250020013241090874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505010298513983873492112560523127766883470353873416044546662216409467178742521211860625668449115364363746377597494520176559251169022851413003172686964701250020013241090874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082E0AtanShifted.hi) = q11EdgeS001G000082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (505010298514281884349030557862004317529325547516075634608061604039360912951248796371726839299790933600014358811455523721663820536171083332559408764855325417802507452840763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505010298514281884349030557862004317529325547516075634608061604039360912951248796371726839299790933600014358811455523721663820536171083332559408764855325417802507452840763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082E0AtanShifted.lo) = q11EdgeS001G000082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082E0AtanValue_exact : atanI q11EdgeS001G000082E0AtanArgument = q11EdgeS001G000082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082E0AtanArgument q11EdgeS001G000082E0AtanMagnitude q11EdgeS001G000082E0AtanPositive q11EdgeS001G000082E0AtanValue
    q11EdgeS001G000082E0AtanMagnitude_exact q11EdgeS001G000082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082E0AtanArgument = N3.frac (3007818720256179521441) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (0 : Int) * 88946765925000000000 ≤ (3007818720256179521441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007818720256179521441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082E0AtanPositive.lo = N3.frac (505010298513983873492112560523127766883470353873416044546662216409467178742521211860625668449115364363746377597494520176559251169022851413003172686964701250020013241090874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0340cf81f872374
  have hBridge10 : q11EdgeS001G000082E0AtanPositive.hi = N3.frac (505010298514281884349030557862004317529325547516075634608061604039360912951248796371726839299790933600014358811455523721663820536171083332559408764855325417802507452840763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5ccfeb0a41dee1e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1694603705525 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (505010298513983873492112560523127766883470353873416044546662216409467178742521211860625668449115364363746377597494520176559251169022851413003172686964701250020013241090874923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 223495480653379416832562931257775402609186668973337346868830745099745383084051181577826028339282597504195857832643065583508143511924213203290969290556471288901416527748661248 rfl
  have hInt13 : (505010298513983873492112560523127766883470353873416044546662216409467178742521211860625668449115364363746377597494520176559251169022851413003172686964701250020013241090874923 : Int) * 1099511627776 < ((1694603705525 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104170919197024384355757357394667272527699199835573438558446720846677609936056741365989307902540408626607899248525697524514503868318914641347216321140066311098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G000082E0AtanPositive.lo) = N3.frac (1694603705525) 1099511627776 := root129_rdn_cert (1694603705525 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1694603705527 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (505010298514281884349030557862004317529325547516075634608061604039360912951248796371726839299790933600014358811455523721663820536171083332559408764855325417802507452840763861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 223495483187803500262435130345680797096633542430539038835611616894484181617396762879788452341856751285043645215906003484144153083319302931910886886035480767319828135344603135 rfl
  have hInt17 : (505010298514281884349030557862004317529325547516075634608061604039360912951248796371726839299790933600014358811455523721663820536171083332559408764855325417802507452840763861 : Int) * 1099511627776 ≤ (1694603705527 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104170916662600300925885158306761878040252326378371746591665849051938811402711160064026883899966254845760111865262759623878494296923824912727298725661056832680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G000082E0AtanPositive.hi) = N3.frac (1694603705527) 1099511627776 := root129_rup_cert (1694603705527 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082E0AtanValue.lo = N3.frac (1694603705525) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G000082E0AtanValue.hi = N3.frac (1694603705527) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694603705525 : Int) * 1099511627776 = (1694603705525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082E0AtanPositive.lo) = q11EdgeS001G000082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694603705527 : Int) * 1099511627776 = (1694603705527 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082E0AtanPositive.hi) = q11EdgeS001G000082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082E0 : EV := ⟨⟨((-50800952485 : Rat) / 274877906944), ((-50800952419 : Rat) / 274877906944)⟩, ⟨((7538041877 : Rat) / 8589934592), ((1929738720731 : Rat) / 2199023255552)⟩, ⟨((1694603705525 : Rat) / 1099511627776), ((1694603705527 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G000082E0AtU_exact : edge q11EdgeS001G000082E0U q11EdgeS001G000082Y = q11EdgeS001G000082E0 := by
  refine q11Edge082_exact q11EdgeS001G000082E0U q11EdgeS001G000082Y q11EdgeS001G000082E0LogArgument q11EdgeS001G000082E0AtanArgument q11EdgeS001G000082E0LogValue q11EdgeS001G000082E0AtanValue q11EdgeS001G000082E0
    q11EdgeS001G000082E0LogArgument_exact q11EdgeS001G000082E0AtanArgument_exact q11EdgeS001G000082E0LogValue_exact q11EdgeS001G000082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082E0U = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge5 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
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
  have hInt17 : 0 < (1251206922395609045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251206922395609044999 rfl
  have hInt18 : (0 : Int) * 1251206922395609045000 ≤ (3007818720256179521441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007818720256179521441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082E0LogValue.lo = N3.frac (7538041877) (4294967296) := rfl
  have hBridge25 : q11EdgeS001G000082E0LogValue.hi = N3.frac (1929738720731) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (7538041877 : Int) * (8589934592 : Int) = (7538041877 : Int) * 2 * 4294967296 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.lo) = N3.frac (7538041877) (8589934592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1929738720731 : Int) * (2199023255552 : Int) = (1929738720731 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.hi) = N3.frac (1929738720731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082E0AtanValue.lo = N3.frac (1694603705525) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G000082E0AtanValue.hi = N3.frac (1694603705527) (1099511627776) := rfl
  have hInt38 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((7538041877 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-1051892715 : Int) * 8589934592 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.lo) - (1 : Rat)) = N3.frac (-1051892715) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2149557124887180328910716928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007818720256179521441 : Int) * (-1051892715 : Int) * (2149557124887180328910716928000 : Int) = (-632780519975619634467194840463 : Int) * 1251206922395609045000 * 8589934592 := rfl
  have hBridge47 : (q11EdgeS001G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.lo) - (1 : Rat))) = N3.frac (-632780519975619634467194840463) (2149557124887180328910716928000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (1694603705525 : Int) * (4299114249774360657821433856 : Int) = (471029747284280638236328125 : Int) * 250241384479121809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082E0AtanValue.lo) = N3.frac (471029747284280638236328125) (4299114249774360657821433856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2149557124887180328910716928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2149557124887180328910716928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-632780519975619634467194840463 : Int) * 4299114249774360657821433856 + (471029747284280638236328125 : Int) * 2149557124887180328910716928000) * (2149557124887180328910716928000 : Int) = (-397265646333479315349030777963 : Int) * 2149557124887180328910716928000 * 4299114249774360657821433856 := rfl
  have hBridge57 : ((q11EdgeS001G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082E0AtanValue.lo)) = N3.frac (-397265646333479315349030777963) (2149557124887180328910716928000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1929738720731 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269284534821 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.hi) - (1 : Rat)) = N3.frac (-269284534821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007818720256179521441 : Int) * (-269284534821 : Int) * (2751433119855590821005717667840000 : Int) = (-809959064910080832381906080597061 : Int) * 1251206922395609045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.hi) - (1 : Rat))) = N3.frac (-809959064910080832381906080597061) (2751433119855590821005717667840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (1694603705527 : Int) * (4299114249774360657821433856 : Int) = (471029747284836555523359375 : Int) * 250241384479121809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082E0AtanValue.hi) = N3.frac (471029747284836555523359375) (4299114249774360657821433856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-809959064910080832381906080597061 : Int) * 4299114249774360657821433856 + (471029747284836555523359375 : Int) * 2751433119855590821005717667840000) * (2751433119855590821005717667840000 : Int) = (-508500026647785436846956080597061 : Int) * 2751433119855590821005717667840000 * 4299114249774360657821433856 := rfl
  have hBridge77 : ((q11EdgeS001G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082E0AtanValue.hi)) = N3.frac (-508500026647785436846956080597061) (2751433119855590821005717667840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2149557124887180328910716928000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-203203809940 : Int) * 2149557124887180328910716928000 ≤ (-397265646333479315349030777963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1138867353441157604430904819712 rfl
  have hInt80 : (-397265646333479315349030777963 : Int) * 1099511627776 < ((-203203809940 : Int)+1) * 2149557124887180328910716928000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010689771446022724479812108287 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082E0AtanValue.lo))) = N3.frac (-203203809940) 1099511627776 := root129_rdn_cert (-203203809940 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751433119855590821005717667840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-203203809676 : Int)-1) * 2751433119855590821005717667840000 < (-508500026647785436846956080597061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2483864622850097536500073616113663 rfl
  have hInt84 : (-508500026647785436846956080597061 : Int) * 1099511627776 ≤ (-203203809676 : Int) * 2751433119855590821005717667840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267568497005493284505644051726336 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082E0AtanValue.hi))) = N3.frac (-203203809676) 1099511627776 := root129_rup_cert (-203203809676 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082E0.g.lo = N3.frac (-50800952485) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-203203809940 : Int) * 274877906944 = (-50800952485 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082E0AtanValue.lo))) = q11EdgeS001G000082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082E0.g.hi = N3.frac (-50800952419) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-203203809676 : Int) * 274877906944 = (-50800952419 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082E0AtanValue.hi))) = q11EdgeS001G000082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082E0.l.lo = N3.frac (7538041877) (8589934592) := rfl
  have hInt97 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7538041877 : Int) * 8589934592 = (7538041877 : Int) * 8589934592 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.lo) = q11EdgeS001G000082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082E0.l.hi = N3.frac (1929738720731) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1929738720731 : Int) * 2199023255552 = (1929738720731 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E0LogValue.hi) = q11EdgeS001G000082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082E0.a.lo = N3.frac (1694603705525) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1694603705525 : Int) * 1099511627776 = (1694603705525 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G000082E0AtanValue.lo = q11EdgeS001G000082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082E0.a.hi = N3.frac (1694603705527) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1694603705527 : Int) * 1099511627776 = (1694603705527 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G000082E0AtanValue.hi = q11EdgeS001G000082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082E0_exact : edge (q11EdgeS001G000082X) q11EdgeS001G000082Y = q11EdgeS001G000082E0 := by
  rw [q11EdgeS001G000082E0U_exact]
  exact q11EdgeS001G000082E0AtU_exact

end Li2Lean.P0.Q11Data
end
