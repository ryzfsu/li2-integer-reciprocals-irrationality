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
def q11EdgeS000G032082F00U : Rat := ((13859832017122521 : Rat) / 4771335707551250)
def q11EdgeS000G032082F00LogArgument : Rat := ((192169063924397841318878631645441 : Rat) / 22765644434153587466271376562500)
def q11EdgeS000G032082F00AtanArgument : Rat := ((4619944005707507 : Rat) / 90750195312500)
theorem q11EdgeS000G032082F00U_exact : q11EdgeS000G032082X + frequencyEdge 0 = q11EdgeS000G032082F00U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 2 + (1 : Int) * 2385667853775625) * (4771335707551250 : Int) = (13859832017122521 : Int) * 2385667853775625 * 2 := rfl
  have hBridge7 : (q11EdgeS000G032082X + frequencyEdge 0) = N3.frac (13859832017122521) (4771335707551250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082F00U = N3.frac (13859832017122521) (4771335707551250) := rfl
  have hInt9 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13859832017122521 : Int) * 4771335707551250 = (13859832017122521 : Int) * 4771335707551250 := rfl
  have hBridge12 : (q11EdgeS000G032082X + frequencyEdge 0) = q11EdgeS000G032082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082F00LogArgument_exact : q11EdgeS000G032082F00U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082F00LogArgument := by
  have hBridge1 : q11EdgeS000G032082F00U = N3.frac (13859832017122521) (4771335707551250) := rfl
  have hInt2 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13859832017122521 : Int) * (13859832017122521 : Int) * (22765644434153587466271376562500 : Int) = (192094943542854529246124725395441 : Int) * 4771335707551250 * 4771335707551250 := rfl
  have hBridge6 : (q11EdgeS000G032082F00U * q11EdgeS000G032082F00U) = N3.frac (192094943542854529246124725395441) (22765644434153587466271376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00U ^ 2) = (q11EdgeS000G032082F00U * q11EdgeS000G032082F00U) := pow_two q11EdgeS000G032082F00U
  have hBridge8 : (q11EdgeS000G032082F00U ^ 2) = N3.frac (192094943542854529246124725395441) (22765644434153587466271376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt10 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217800468750 : Int) * (217800468750 : Int) * (14570012437858295978413681 : Int) = (47437044187719726562500 : Int) * 3817068566041 * 3817068566041 := rfl
  have hBridge14 : (q11EdgeS000G032082Y * q11EdgeS000G032082Y) = N3.frac (47437044187719726562500) (14570012437858295978413681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G032082Y ^ 2) = (q11EdgeS000G032082Y * q11EdgeS000G032082Y) := pow_two q11EdgeS000G032082Y
  have hBridge16 : (q11EdgeS000G032082Y ^ 2) = N3.frac (47437044187719726562500) (14570012437858295978413681) := hBridge15.trans hBridge14
  have hInt17 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((192094943542854529246124725395441 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 22765644434153587466271376562500) * (22765644434153587466271376562500 : Int) = (192169063924397841318878631645441 : Int) * 22765644434153587466271376562500 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082F00U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (192169063924397841318878631645441) (22765644434153587466271376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082F00LogArgument = N3.frac (192169063924397841318878631645441) (22765644434153587466271376562500) := rfl
  have hInt23 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192169063924397841318878631645441 : Int) * 22765644434153587466271376562500 = (192169063924397841318878631645441 : Int) * 22765644434153587466271376562500 := rfl
  have hBridge26 : ((q11EdgeS000G032082F00U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082F00AtanArgument_exact : q11EdgeS000G032082F00U / q11EdgeS000G032082Y = q11EdgeS000G032082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G032082F00U = N3.frac (13859832017122521) (4771335707551250) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90750195312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13859832017122521 : Int) * 3817068566041 * (90750195312500 : Int) = (4619944005707507 : Int) * 4771335707551250 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082F00U / q11EdgeS000G032082Y) = N3.frac (4619944005707507) (90750195312500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082F00AtanArgument = N3.frac (4619944005707507) (90750195312500) := rfl
  have hInt10 : (90750195312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (90750195312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4619944005707507 : Int) * 90750195312500 = (4619944005707507 : Int) * 90750195312500 := rfl
  have hBridge13 : (q11EdgeS000G032082F00U / q11EdgeS000G032082Y) = q11EdgeS000G032082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082F00LogK : Int := 3
def q11EdgeS000G032082F00LogDown : Rat := ((1160147919899 : Rat) / 1099511627776)
def q11EdgeS000G032082F00LogUp : Rat := ((290036979975 : Rat) / 274877906944)
def q11EdgeS000G032082F00LogY : Rat := ((60636292123 : Rat) / 2259659547675)
theorem q11EdgeS000G032082F00LogK_exact : logRed q11EdgeS000G032082F00LogArgument = q11EdgeS000G032082F00LogK := by
  have hBridge1 : q11EdgeS000G032082F00LogArgument = N3.frac (192169063924397841318878631645441) (22765644434153587466271376562500) := rfl
  have hInt2 : (22765644434153587466271376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1703608563536784418807759225839 : Int) * 192169063924397841318878631645441 + (14380478615281672948698881102332 : Int) * 22765644434153587466271376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082F00LogArgument.num = (192169063924397841318878631645441 : Int) ∧ q11EdgeS000G032082F00LogArgument.den = (22765644434153587466271376562500 : Nat) := N3.canonical hInt2 (-1703608563536784418807759225839) (14380478615281672948698881102332) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 107 ≤ 192169063924397841318878631645441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (192169063924397841318878631645441 : Nat) < 2 ^ (107 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 192169063924397841318878631645441 = 107 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 104 ≤ 22765644434153587466271376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (22765644434153587466271376562500 : Nat) < 2 ^ (104 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 22765644434153587466271376562500 = 104 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (182125155473228699730171012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192169063924397841318878631645441 : Int) * 1 * (182125155473228699730171012500000 : Int) = (192169063924397841318878631645441 : Int) * 22765644434153587466271376562500 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082F00LogArgument / pow2z (3 : Int)) = N3.frac (192169063924397841318878631645441) (182125155473228699730171012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (182125155473228699730171012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182125155473228699730171012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (192169063924397841318878631645441 : Int) * 3 ≤ (4 : Int) * 182125155473228699730171012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151993430119721274964048155063677 rfl
  have hBridge42 : (q11EdgeS000G032082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (182125155473228699730171012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182125155473228699730171012499999 rfl
  have hInt45 : (2 : Int) * 182125155473228699730171012500000 ≤ (192169063924397841318878631645441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212256880826736124496293869936323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G032082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (107 : Int) - 104 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G032082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 192169063924397841318878631645441 : Int) - (Nat.log2 22765644434153587466271376562500 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G032082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G032082F00LogDown_exact : rdn (q11EdgeS000G032082F00LogArgument / pow2z q11EdgeS000G032082F00LogK) = q11EdgeS000G032082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G032082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G032082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F00LogArgument = N3.frac (192169063924397841318878631645441) (22765644434153587466271376562500) := rfl
  have hInt10 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (182125155473228699730171012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (192169063924397841318878631645441 : Int) * 1 * (182125155473228699730171012500000 : Int) = (192169063924397841318878631645441 : Int) * 22765644434153587466271376562500 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F00LogArgument / pow2z q11EdgeS000G032082F00LogK) = N3.frac (192169063924397841318878631645441) (182125155473228699730171012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (182125155473228699730171012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160147919899 : Int) * 182125155473228699730171012500000 ≤ (192169063924397841318878631645441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156618135674432236040611461869216 rfl
  have hInt18 : (192169063924397841318878631645441 : Int) * 1099511627776 < ((1160147919899 : Int)+1) * 182125155473228699730171012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25507019798796463689559550630783 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082F00LogArgument / pow2z q11EdgeS000G032082F00LogK)) = N3.frac (1160147919899) 1099511627776 := root129_rdn_cert (1160147919899 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082F00LogDown = N3.frac (1160147919899) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160147919899 : Int) * 1099511627776 = (1160147919899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082F00LogArgument / pow2z q11EdgeS000G032082F00LogK)) = q11EdgeS000G032082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082F00LogUp_exact : rup (q11EdgeS000G032082F00LogArgument / pow2z q11EdgeS000G032082F00LogK) = q11EdgeS000G032082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G032082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G032082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F00LogArgument = N3.frac (192169063924397841318878631645441) (22765644434153587466271376562500) := rfl
  have hInt10 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (182125155473228699730171012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (192169063924397841318878631645441 : Int) * 1 * (182125155473228699730171012500000 : Int) = (192169063924397841318878631645441 : Int) * 22765644434153587466271376562500 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F00LogArgument / pow2z q11EdgeS000G032082F00LogK) = N3.frac (192169063924397841318878631645441) (182125155473228699730171012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (182125155473228699730171012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160147919900 : Int)-1) * 182125155473228699730171012500000 < (192169063924397841318878631645441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156618135674432236040611461869215 rfl
  have hInt18 : (192169063924397841318878631645441 : Int) * 1099511627776 ≤ (1160147919900 : Int) * 182125155473228699730171012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25507019798796463689559550630784 rfl
  have hBridge19 : (rup (q11EdgeS000G032082F00LogArgument / pow2z q11EdgeS000G032082F00LogK)) = N3.frac (1160147919900) 1099511627776 := root129_rup_cert (1160147919900 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082F00LogUp = N3.frac (290036979975) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160147919900 : Int) * 274877906944 = (290036979975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082F00LogArgument / pow2z q11EdgeS000G032082F00LogK)) = q11EdgeS000G032082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082F00LogY_exact : logCoordinate q11EdgeS000G032082F00LogDown = q11EdgeS000G032082F00LogY := by
  have hBridge1 : q11EdgeS000G032082F00LogDown = N3.frac (1160147919899) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160147919899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60636292123 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082F00LogDown - (1 : Rat)) = N3.frac (60636292123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160147919899 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2259659547675 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082F00LogDown + (1 : Rat)) = N3.frac (2259659547675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60636292123 : Int) * 1099511627776 * (2259659547675 : Int) = (60636292123 : Int) * 1099511627776 * (2259659547675 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082F00LogDown - (1 : Rat)) / (q11EdgeS000G032082F00LogDown + (1 : Rat))) = N3.frac (60636292123) (2259659547675) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082F00LogDown = ((q11EdgeS000G032082F00LogDown - (1 : Rat)) / (q11EdgeS000G032082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082F00LogDown = N3.frac (60636292123) (2259659547675) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt23 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60636292123 : Int) * 2259659547675 = (60636292123 : Int) * 2259659547675 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082F00LogDown = q11EdgeS000G032082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082F00LogH0 : Rat := ((24301463235569056632215134707462077906786505132971743259939225847018110787122498232491080796993050725925629654669125764836788 : Rat) / 24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375)
def q11EdgeS000G032082F00LogH1 : Rat := ((1586750209723304478469327645294531435162735631051632661855203937158525241538752957939104419631617197 : Rat) / 4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375)
def q11EdgeS000G032082F00LogH2 : Rat := ((186470246366744953483770811431517293833797080885052812059989386739107236768 : Rat) / 931871663357601355065488920058856625626191492706615352642105662144287109375)
def q11EdgeS000G032082F00LogH3 : Rat := ((26086472124457372586122185841129709588419712475317 : Rat) / 182503031950950079844692077029369877756704846484375)
def q11EdgeS000G032082F00LogH4 : Rat := ((567674392168570441450364 : Rat) / 5106061271398785597905625)
def q11EdgeS000G032082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082F00LogP1 : Rat := ((3676759922425791847129 : Rat) / 5106061271398785597905625)
def q11EdgeS000G032082F00LogP2 : Rat := ((13518563527156514881457814624957525705542641 : Rat) / 26071861707278582834956011004195696822386406640625)
def q11EdgeS000G032082F00LogP3 : Rat := ((49704512585416126672099375571211390827876290944166502064662927689 : Rat) / 133124523336800193580784131436979517946598784672373621806015094592041015625)
def q11EdgeS000G032082F00LogP4 : Rat := ((182751559837766392464841179664273735618527544494249508911704975287538900437468269254881 : Rat) / 679741972883459300142911857055452936702197474564996560351130237885704483662289327279419097900390625)
def q11EdgeS000G032082F00LogP5 : Rat := ((671933610972298418042279367306006559438300422228822196320109922343339463140812085856762504205644501489086649 : Rat) / 3470804162284435038042366451102812458384466997484370105964342325270709600087062779186169569949454288870817017459869384765625)
def q11EdgeS000G032082F00LogP6 : Rat := ((2470538571353790129045808324307068779434523809766435430183026859179777132120025377952372997997708392436332114585441973312842880721 : Rat) / 17722138713650259346933469323088070230756150655708468485637729409523581071801855117755762303910716007484126300176603622814482322192251682281494140625)
theorem q11EdgeS000G032082F00LogH6_exact : hsum (q11EdgeS000G032082F00LogY ^ 2) 6 0 = q11EdgeS000G032082F00LogH6 := by
  have hBridge1 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt2 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge6 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge8 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082F00LogH5_exact : hsum (q11EdgeS000G032082F00LogY ^ 2) 5 1 = q11EdgeS000G032082F00LogH5 := by
  have hBridge1 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt2 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge6 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge8 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3676759922425791847129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5106061271398785597905625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH6)) = q11EdgeS000G032082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F00LogY ^ 2) 5 0 q11EdgeS000G032082F00LogH6 q11EdgeS000G032082F00LogH5 q11EdgeS000G032082F00LogH6_exact hBridge32
theorem q11EdgeS000G032082F00LogH4_exact : hsum (q11EdgeS000G032082F00LogY ^ 2) 4 2 = q11EdgeS000G032082F00LogH4 := by
  have hBridge1 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt2 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge6 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge8 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F00LogH4 = N3.frac (567674392168570441450364) (5106061271398785597905625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3676759922425791847129 : Int) * (1 : Int) * (5106061271398785597905625 : Int) = (334250902038708349739 : Int) * 5106061271398785597905625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH5) = N3.frac (334250902038708349739) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5106061271398785597905625 + (334250902038708349739 : Int) * 9) * (5106061271398785597905625 : Int) = (567674392168570441450364 : Int) * 9 * 5106061271398785597905625 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH5)) = N3.frac (567674392168570441450364) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (567674392168570441450364 : Int) * 5106061271398785597905625 = (567674392168570441450364 : Int) * 5106061271398785597905625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH5)) = q11EdgeS000G032082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F00LogY ^ 2) 4 1 q11EdgeS000G032082F00LogH5 q11EdgeS000G032082F00LogH4 q11EdgeS000G032082F00LogH5_exact hBridge32
theorem q11EdgeS000G032082F00LogH3_exact : hsum (q11EdgeS000G032082F00LogY ^ 2) 3 3 = q11EdgeS000G032082F00LogH3 := by
  have hBridge1 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt2 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge6 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge8 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F00LogH3 = N3.frac (26086472124457372586122185841129709588419712475317) (182503031950950079844692077029369877756704846484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F00LogH4 = N3.frac (567674392168570441450364) (5106061271398785597905625) := rfl
  have hInt19 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26071861707278582834956011004195696822386406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3676759922425791847129 : Int) * (567674392168570441450364 : Int) * (26071861707278582834956011004195696822386406640625 : Int) = (2087202454112821595167833847716109433329404956 : Int) * 5106061271398785597905625 * 5106061271398785597905625 := rfl
  have hBridge23 : ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH4) = N3.frac (2087202454112821595167833847716109433329404956) (26071861707278582834956011004195696822386406640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26071861707278582834956011004195696822386406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (182503031950950079844692077029369877756704846484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26071861707278582834956011004195696822386406640625 + (2087202454112821595167833847716109433329404956 : Int) * 7) * (182503031950950079844692077029369877756704846484375 : Int) = (26086472124457372586122185841129709588419712475317 : Int) * 7 * 26071861707278582834956011004195696822386406640625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH4)) = N3.frac (26086472124457372586122185841129709588419712475317) (182503031950950079844692077029369877756704846484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (182503031950950079844692077029369877756704846484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182503031950950079844692077029369877756704846484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26086472124457372586122185841129709588419712475317 : Int) * 182503031950950079844692077029369877756704846484375 = (26086472124457372586122185841129709588419712475317 : Int) * 182503031950950079844692077029369877756704846484375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH4)) = q11EdgeS000G032082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F00LogY ^ 2) 3 2 q11EdgeS000G032082F00LogH4 q11EdgeS000G032082F00LogH3 q11EdgeS000G032082F00LogH4_exact hBridge32
theorem q11EdgeS000G032082F00LogH2_exact : hsum (q11EdgeS000G032082F00LogY ^ 2) 2 4 = q11EdgeS000G032082F00LogH2 := by
  have hBridge1 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt2 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge6 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge8 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F00LogH2 = N3.frac (186470246366744953483770811431517293833797080885052812059989386739107236768) (931871663357601355065488920058856625626191492706615352642105662144287109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F00LogH3 = N3.frac (26086472124457372586122185841129709588419712475317) (182503031950950079844692077029369877756704846484375) := rfl
  have hInt19 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182503031950950079844692077029369877756704846484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (931871663357601355065488920058856625626191492706615352642105662144287109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3676759922425791847129 : Int) * (26086472124457372586122185841129709588419712475317 : Int) * (931871663357601355065488920058856625626191492706615352642105662144287109375 : Int) = (95913695224682470673027419745968708558782343729741531568254310249814893 : Int) * 5106061271398785597905625 * 182503031950950079844692077029369877756704846484375 := rfl
  have hBridge23 : ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH3) = N3.frac (95913695224682470673027419745968708558782343729741531568254310249814893) (931871663357601355065488920058856625626191492706615352642105662144287109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (931871663357601355065488920058856625626191492706615352642105662144287109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (931871663357601355065488920058856625626191492706615352642105662144287109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 931871663357601355065488920058856625626191492706615352642105662144287109375 + (95913695224682470673027419745968708558782343729741531568254310249814893 : Int) * 5) * (931871663357601355065488920058856625626191492706615352642105662144287109375 : Int) = (186470246366744953483770811431517293833797080885052812059989386739107236768 : Int) * 5 * 931871663357601355065488920058856625626191492706615352642105662144287109375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH3)) = N3.frac (186470246366744953483770811431517293833797080885052812059989386739107236768) (931871663357601355065488920058856625626191492706615352642105662144287109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (931871663357601355065488920058856625626191492706615352642105662144287109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (931871663357601355065488920058856625626191492706615352642105662144287109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186470246366744953483770811431517293833797080885052812059989386739107236768 : Int) * 931871663357601355065488920058856625626191492706615352642105662144287109375 = (186470246366744953483770811431517293833797080885052812059989386739107236768 : Int) * 931871663357601355065488920058856625626191492706615352642105662144287109375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH3)) = q11EdgeS000G032082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F00LogY ^ 2) 2 3 q11EdgeS000G032082F00LogH3 q11EdgeS000G032082F00LogH2 q11EdgeS000G032082F00LogH3_exact hBridge32
theorem q11EdgeS000G032082F00LogH1_exact : hsum (q11EdgeS000G032082F00LogY ^ 2) 1 5 = q11EdgeS000G032082F00LogH1 := by
  have hBridge1 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt2 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge6 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge8 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F00LogH1 = N3.frac (1586750209723304478469327645294531435162735631051632661855203937158525241538752957939104419631617197) (4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F00LogH2 = N3.frac (186470246366744953483770811431517293833797080885052812059989386739107236768) (931871663357601355065488920058856625626191492706615352642105662144287109375) := rfl
  have hInt19 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (931871663357601355065488920058856625626191492706615352642105662144287109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3676759922425791847129 : Int) * (186470246366744953483770811431517293833797080885052812059989386739107236768 : Int) * (4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375 : Int) = (685606328566111469199978831807916190941523733307354369233382091881446326744527620459857864039072 : Int) * 5106061271398785597905625 * 931871663357601355065488920058856625626191492706615352642105662144287109375 := rfl
  have hBridge23 : ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH2) = N3.frac (685606328566111469199978831807916190941523733307354369233382091881446326744527620459857864039072) (4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375 + (685606328566111469199978831807916190941523733307354369233382091881446326744527620459857864039072 : Int) * 3) * (4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375 : Int) = (1586750209723304478469327645294531435162735631051632661855203937158525241538752957939104419631617197 : Int) * 3 * 4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH2)) = N3.frac (1586750209723304478469327645294531435162735631051632661855203937158525241538752957939104419631617197) (4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1586750209723304478469327645294531435162735631051632661855203937158525241538752957939104419631617197 : Int) * 4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375 = (1586750209723304478469327645294531435162735631051632661855203937158525241538752957939104419631617197 : Int) * 4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH2)) = q11EdgeS000G032082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F00LogY ^ 2) 1 4 q11EdgeS000G032082F00LogH2 q11EdgeS000G032082F00LogH1 q11EdgeS000G032082F00LogH2_exact hBridge32
theorem q11EdgeS000G032082F00LogH0_exact : hsum (q11EdgeS000G032082F00LogY ^ 2) 0 6 = q11EdgeS000G032082F00LogH0 := by
  have hBridge1 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt2 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge6 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge8 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F00LogH0 = N3.frac (24301463235569056632215134707462077906786505132971743259939225847018110787122498232491080796993050725925629654669125764836788) (24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F00LogH1 = N3.frac (1586750209723304478469327645294531435162735631051632661855203937158525241538752957939104419631617197) (4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375) := rfl
  have hInt19 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3676759922425791847129 : Int) * (1586750209723304478469327645294531435162735631051632661855203937158525241538752957939104419631617197 : Int) * (24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375 : Int) = (5834099578011365918569549742390698095236150581152518188829570123143586513058778187893807346870703829910532450040071477413 : Int) * 5106061271398785597905625 * 4758193810184215101000382999388170556915382321954975922457911665199931385636025290955933685302734375 := rfl
  have hBridge23 : ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH1) = N3.frac (5834099578011365918569549742390698095236150581152518188829570123143586513058778187893807346870703829910532450040071477413) (24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375 + (5834099578011365918569549742390698095236150581152518188829570123143586513058778187893807346870703829910532450040071477413 : Int) * 1) * (24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375 : Int) = (24301463235569056632215134707462077906786505132971743259939225847018110787122498232491080796993050725925629654669125764836788 : Int) * 1 * 24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH1)) = N3.frac (24301463235569056632215134707462077906786505132971743259939225847018110787122498232491080796993050725925629654669125764836788) (24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24301463235569056632215134707462077906786505132971743259939225847018110787122498232491080796993050725925629654669125764836788 : Int) * 24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375 = (24301463235569056632215134707462077906786505132971743259939225847018110787122498232491080796993050725925629654669125764836788 : Int) * 24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082F00LogY ^ 2) * q11EdgeS000G032082F00LogH1)) = q11EdgeS000G032082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F00LogY ^ 2) 0 5 q11EdgeS000G032082F00LogH1 q11EdgeS000G032082F00LogH0 q11EdgeS000G032082F00LogH1_exact hBridge32
theorem q11EdgeS000G032082F00LogP0_exact : (q11EdgeS000G032082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082F00LogP0 := by
  have hBridge1 : q11EdgeS000G032082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082F00LogP1_exact : (q11EdgeS000G032082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082F00LogP1 := by
  have hBridge1 : q11EdgeS000G032082F00LogP1 = N3.frac (3676759922425791847129) (5106061271398785597905625) := rfl
  have hBridge2 : q11EdgeS000G032082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt4 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge8 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge10 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3676759922425791847129 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 1 * 5106061271398785597905625 := rfl
  have hBridge15 : (q11EdgeS000G032082F00LogP0 * (q11EdgeS000G032082F00LogY ^ 2)) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3676759922425791847129 : Int) * 5106061271398785597905625 = (3676759922425791847129 : Int) * 5106061271398785597905625 := rfl
  have hBridge19 : (q11EdgeS000G032082F00LogP0 * (q11EdgeS000G032082F00LogY ^ 2)) = q11EdgeS000G032082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F00LogY ^ 2) 0 q11EdgeS000G032082F00LogP0 q11EdgeS000G032082F00LogP1 q11EdgeS000G032082F00LogP0_exact hBridge19
theorem q11EdgeS000G032082F00LogP2_exact : (q11EdgeS000G032082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082F00LogP2 := by
  have hBridge1 : q11EdgeS000G032082F00LogP2 = N3.frac (13518563527156514881457814624957525705542641) (26071861707278582834956011004195696822386406640625) := rfl
  have hBridge2 : q11EdgeS000G032082F00LogP1 = N3.frac (3676759922425791847129) (5106061271398785597905625) := rfl
  have hBridge3 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt4 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge8 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge10 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge9.trans hBridge8
  have hInt11 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26071861707278582834956011004195696822386406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3676759922425791847129 : Int) * (3676759922425791847129 : Int) * (26071861707278582834956011004195696822386406640625 : Int) = (13518563527156514881457814624957525705542641 : Int) * 5106061271398785597905625 * 5106061271398785597905625 := rfl
  have hBridge15 : (q11EdgeS000G032082F00LogP1 * (q11EdgeS000G032082F00LogY ^ 2)) = N3.frac (13518563527156514881457814624957525705542641) (26071861707278582834956011004195696822386406640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26071861707278582834956011004195696822386406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26071861707278582834956011004195696822386406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13518563527156514881457814624957525705542641 : Int) * 26071861707278582834956011004195696822386406640625 = (13518563527156514881457814624957525705542641 : Int) * 26071861707278582834956011004195696822386406640625 := rfl
  have hBridge19 : (q11EdgeS000G032082F00LogP1 * (q11EdgeS000G032082F00LogY ^ 2)) = q11EdgeS000G032082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F00LogY ^ 2) 1 q11EdgeS000G032082F00LogP1 q11EdgeS000G032082F00LogP2 q11EdgeS000G032082F00LogP1_exact hBridge19
theorem q11EdgeS000G032082F00LogP3_exact : (q11EdgeS000G032082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082F00LogP3 := by
  have hBridge1 : q11EdgeS000G032082F00LogP3 = N3.frac (49704512585416126672099375571211390827876290944166502064662927689) (133124523336800193580784131436979517946598784672373621806015094592041015625) := rfl
  have hBridge2 : q11EdgeS000G032082F00LogP2 = N3.frac (13518563527156514881457814624957525705542641) (26071861707278582834956011004195696822386406640625) := rfl
  have hBridge3 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt4 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge8 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge10 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge9.trans hBridge8
  have hInt11 : (26071861707278582834956011004195696822386406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133124523336800193580784131436979517946598784672373621806015094592041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13518563527156514881457814624957525705542641 : Int) * (3676759922425791847129 : Int) * (133124523336800193580784131436979517946598784672373621806015094592041015625 : Int) = (49704512585416126672099375571211390827876290944166502064662927689 : Int) * 26071861707278582834956011004195696822386406640625 * 5106061271398785597905625 := rfl
  have hBridge15 : (q11EdgeS000G032082F00LogP2 * (q11EdgeS000G032082F00LogY ^ 2)) = N3.frac (49704512585416126672099375571211390827876290944166502064662927689) (133124523336800193580784131436979517946598784672373621806015094592041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133124523336800193580784131436979517946598784672373621806015094592041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133124523336800193580784131436979517946598784672373621806015094592041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49704512585416126672099375571211390827876290944166502064662927689 : Int) * 133124523336800193580784131436979517946598784672373621806015094592041015625 = (49704512585416126672099375571211390827876290944166502064662927689 : Int) * 133124523336800193580784131436979517946598784672373621806015094592041015625 := rfl
  have hBridge19 : (q11EdgeS000G032082F00LogP2 * (q11EdgeS000G032082F00LogY ^ 2)) = q11EdgeS000G032082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F00LogY ^ 2) 2 q11EdgeS000G032082F00LogP2 q11EdgeS000G032082F00LogP3 q11EdgeS000G032082F00LogP2_exact hBridge19
theorem q11EdgeS000G032082F00LogP4_exact : (q11EdgeS000G032082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082F00LogP4 := by
  have hBridge1 : q11EdgeS000G032082F00LogP4 = N3.frac (182751559837766392464841179664273735618527544494249508911704975287538900437468269254881) (679741972883459300142911857055452936702197474564996560351130237885704483662289327279419097900390625) := rfl
  have hBridge2 : q11EdgeS000G032082F00LogP3 = N3.frac (49704512585416126672099375571211390827876290944166502064662927689) (133124523336800193580784131436979517946598784672373621806015094592041015625) := rfl
  have hBridge3 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt4 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge8 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge10 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge9.trans hBridge8
  have hInt11 : (133124523336800193580784131436979517946598784672373621806015094592041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (679741972883459300142911857055452936702197474564996560351130237885704483662289327279419097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49704512585416126672099375571211390827876290944166502064662927689 : Int) * (3676759922425791847129 : Int) * (679741972883459300142911857055452936702197474564996560351130237885704483662289327279419097900390625 : Int) = (182751559837766392464841179664273735618527544494249508911704975287538900437468269254881 : Int) * 133124523336800193580784131436979517946598784672373621806015094592041015625 * 5106061271398785597905625 := rfl
  have hBridge15 : (q11EdgeS000G032082F00LogP3 * (q11EdgeS000G032082F00LogY ^ 2)) = N3.frac (182751559837766392464841179664273735618527544494249508911704975287538900437468269254881) (679741972883459300142911857055452936702197474564996560351130237885704483662289327279419097900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (679741972883459300142911857055452936702197474564996560351130237885704483662289327279419097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (679741972883459300142911857055452936702197474564996560351130237885704483662289327279419097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182751559837766392464841179664273735618527544494249508911704975287538900437468269254881 : Int) * 679741972883459300142911857055452936702197474564996560351130237885704483662289327279419097900390625 = (182751559837766392464841179664273735618527544494249508911704975287538900437468269254881 : Int) * 679741972883459300142911857055452936702197474564996560351130237885704483662289327279419097900390625 := rfl
  have hBridge19 : (q11EdgeS000G032082F00LogP3 * (q11EdgeS000G032082F00LogY ^ 2)) = q11EdgeS000G032082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F00LogY ^ 2) 3 q11EdgeS000G032082F00LogP3 q11EdgeS000G032082F00LogP4 q11EdgeS000G032082F00LogP3_exact hBridge19
theorem q11EdgeS000G032082F00LogP5_exact : (q11EdgeS000G032082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082F00LogP5 := by
  have hBridge1 : q11EdgeS000G032082F00LogP5 = N3.frac (671933610972298418042279367306006559438300422228822196320109922343339463140812085856762504205644501489086649) (3470804162284435038042366451102812458384466997484370105964342325270709600087062779186169569949454288870817017459869384765625) := rfl
  have hBridge2 : q11EdgeS000G032082F00LogP4 = N3.frac (182751559837766392464841179664273735618527544494249508911704975287538900437468269254881) (679741972883459300142911857055452936702197474564996560351130237885704483662289327279419097900390625) := rfl
  have hBridge3 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt4 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge8 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge10 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge9.trans hBridge8
  have hInt11 : (679741972883459300142911857055452936702197474564996560351130237885704483662289327279419097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3470804162284435038042366451102812458384466997484370105964342325270709600087062779186169569949454288870817017459869384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (182751559837766392464841179664273735618527544494249508911704975287538900437468269254881 : Int) * (3676759922425791847129 : Int) * (3470804162284435038042366451102812458384466997484370105964342325270709600087062779186169569949454288870817017459869384765625 : Int) = (671933610972298418042279367306006559438300422228822196320109922343339463140812085856762504205644501489086649 : Int) * 679741972883459300142911857055452936702197474564996560351130237885704483662289327279419097900390625 * 5106061271398785597905625 := rfl
  have hBridge15 : (q11EdgeS000G032082F00LogP4 * (q11EdgeS000G032082F00LogY ^ 2)) = N3.frac (671933610972298418042279367306006559438300422228822196320109922343339463140812085856762504205644501489086649) (3470804162284435038042366451102812458384466997484370105964342325270709600087062779186169569949454288870817017459869384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3470804162284435038042366451102812458384466997484370105964342325270709600087062779186169569949454288870817017459869384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3470804162284435038042366451102812458384466997484370105964342325270709600087062779186169569949454288870817017459869384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (671933610972298418042279367306006559438300422228822196320109922343339463140812085856762504205644501489086649 : Int) * 3470804162284435038042366451102812458384466997484370105964342325270709600087062779186169569949454288870817017459869384765625 = (671933610972298418042279367306006559438300422228822196320109922343339463140812085856762504205644501489086649 : Int) * 3470804162284435038042366451102812458384466997484370105964342325270709600087062779186169569949454288870817017459869384765625 := rfl
  have hBridge19 : (q11EdgeS000G032082F00LogP4 * (q11EdgeS000G032082F00LogY ^ 2)) = q11EdgeS000G032082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F00LogY ^ 2) 4 q11EdgeS000G032082F00LogP4 q11EdgeS000G032082F00LogP5 q11EdgeS000G032082F00LogP4_exact hBridge19
theorem q11EdgeS000G032082F00LogP6_exact : (q11EdgeS000G032082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082F00LogP6 := by
  have hBridge1 : q11EdgeS000G032082F00LogP6 = N3.frac (2470538571353790129045808324307068779434523809766435430183026859179777132120025377952372997997708392436332114585441973312842880721) (17722138713650259346933469323088070230756150655708468485637729409523581071801855117755762303910716007484126300176603622814482322192251682281494140625) := rfl
  have hBridge2 : q11EdgeS000G032082F00LogP5 = N3.frac (671933610972298418042279367306006559438300422228822196320109922343339463140812085856762504205644501489086649) (3470804162284435038042366451102812458384466997484370105964342325270709600087062779186169569949454288870817017459869384765625) := rfl
  have hBridge3 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hInt4 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge8 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge10 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge9.trans hBridge8
  have hInt11 : (3470804162284435038042366451102812458384466997484370105964342325270709600087062779186169569949454288870817017459869384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17722138713650259346933469323088070230756150655708468485637729409523581071801855117755762303910716007484126300176603622814482322192251682281494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (671933610972298418042279367306006559438300422228822196320109922343339463140812085856762504205644501489086649 : Int) * (3676759922425791847129 : Int) * (17722138713650259346933469323088070230756150655708468485637729409523581071801855117755762303910716007484126300176603622814482322192251682281494140625 : Int) = (2470538571353790129045808324307068779434523809766435430183026859179777132120025377952372997997708392436332114585441973312842880721 : Int) * 3470804162284435038042366451102812458384466997484370105964342325270709600087062779186169569949454288870817017459869384765625 * 5106061271398785597905625 := rfl
  have hBridge15 : (q11EdgeS000G032082F00LogP5 * (q11EdgeS000G032082F00LogY ^ 2)) = N3.frac (2470538571353790129045808324307068779434523809766435430183026859179777132120025377952372997997708392436332114585441973312842880721) (17722138713650259346933469323088070230756150655708468485637729409523581071801855117755762303910716007484126300176603622814482322192251682281494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17722138713650259346933469323088070230756150655708468485637729409523581071801855117755762303910716007484126300176603622814482322192251682281494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17722138713650259346933469323088070230756150655708468485637729409523581071801855117755762303910716007484126300176603622814482322192251682281494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2470538571353790129045808324307068779434523809766435430183026859179777132120025377952372997997708392436332114585441973312842880721 : Int) * 17722138713650259346933469323088070230756150655708468485637729409523581071801855117755762303910716007484126300176603622814482322192251682281494140625 = (2470538571353790129045808324307068779434523809766435430183026859179777132120025377952372997997708392436332114585441973312842880721 : Int) * 17722138713650259346933469323088070230756150655708468485637729409523581071801855117755762303910716007484126300176603622814482322192251682281494140625 := rfl
  have hBridge19 : (q11EdgeS000G032082F00LogP5 * (q11EdgeS000G032082F00LogY ^ 2)) = q11EdgeS000G032082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F00LogY ^ 2) 5 q11EdgeS000G032082F00LogP5 q11EdgeS000G032082F00LogP6 q11EdgeS000G032082F00LogP5_exact hBridge19
def q11EdgeS000G032082F00LogPositive : QI := ⟨((1172696743145 : Rat) / 549755813888), ((2345393486291 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082F00LogPositive_exact : logPos q11EdgeS000G032082F00LogArgument q11EdgeS000G032082F00LogK = q11EdgeS000G032082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082F00LogArgument q11EdgeS000G032082F00LogK q11EdgeS000G032082F00LogDown q11EdgeS000G032082F00LogUp q11EdgeS000G032082F00LogY q11EdgeS000G032082F00LogH0 q11EdgeS000G032082F00LogP6 q11EdgeS000G032082F00LogPositive
    q11EdgeS000G032082F00LogDown_exact q11EdgeS000G032082F00LogUp_exact q11EdgeS000G032082F00LogY_exact q11EdgeS000G032082F00LogH0_exact q11EdgeS000G032082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F00LogDown = N3.frac (1160147919899) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G032082F00LogUp = N3.frac (290036979975) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G032082F00LogY = N3.frac (60636292123) (2259659547675) := rfl
  have hBridge7 : q11EdgeS000G032082F00LogH0 = N3.frac (24301463235569056632215134707462077906786505132971743259939225847018110787122498232491080796993050725925629654669125764836788) (24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375) := rfl
  have hBridge8 : q11EdgeS000G032082F00LogP6 = N3.frac (2470538571353790129045808324307068779434523809766435430183026859179777132120025377952372997997708392436332114585441973312842880721) (17722138713650259346933469323088070230756150655708468485637729409523581071801855117755762303910716007484126300176603622814482322192251682281494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160147919899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160147919898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2259659547675 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259659547674 rfl
  have hInt15 : (0 : Int) * 2259659547675 ≤ (60636292123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60636292123 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G032082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60636292123 : Int) * (24301463235569056632215134707462077906786505132971743259939225847018110787122498232491080796993050725925629654669125764836788 : Int) * (54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125 : Int) = (1473550623768310082090527480703466703900490889437113583414231221686262274159537269410880345198466283818183689313228720785669278585020924 : Int) * 2259659547675 * 24295629135991045266296565157719687208691268982390590741750396276894967200609439454303186989646180022095719122219085693359375 := rfl
  have hBridge21 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogH0) = N3.frac (1473550623768310082090527480703466703900490889437113583414231221686262274159537269410880345198466283818183689313228720785669278585020924) (54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1473550623768310082090527480703466703900490889437113583414231221686262274159537269410880345198466283818183689313228720785669278585020924 : Int) * (54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125 : Int) = (2947101247536620164181054961406933407800981778874227166828462443372524548319074538821760690396932567636367378626457441571338557170041848 : Int) * 1 * 54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogH0)) = N3.frac (2947101247536620164181054961406933407800981778874227166828462443372524548319074538821760690396932567636367378626457441571338557170041848) (54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17722138713650259346933469323088070230756150655708468485637729409523581071801855117755762303910716007484126300176603622814482322192251682281494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40045999949520551384038124188927677211819076263902352554923143871438100041953971632613869708779704417056962750199635414946739434604227050773958861827850341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60636292123 : Int) * (2470538571353790129045808324307068779434523809766435430183026859179777132120025377952372997997708392436332114585441973312842880721 : Int) * (40045999949520551384038124188927677211819076263902352554923143871438100041953971632613869708779704417056962750199635414946739434604227050773958861827850341796875 : Int) = (149804298513747497848055500801348544063644840480396459144995187989580150357265025115693572687646340168338157778649168536863110982999400860683 : Int) * 2259659547675 * 17722138713650259346933469323088070230756150655708468485637729409523581071801855117755762303910716007484126300176603622814482322192251682281494140625 := rfl
  have hBridge31 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogP6) = N3.frac (149804298513747497848055500801348544063644840480396459144995187989580150357265025115693572687646340168338157778649168536863110982999400860683) (40045999949520551384038124188927677211819076263902352554923143871438100041953971632613869708779704417056962750199635414946739434604227050773958861827850341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2259659547675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60636292123 : Int) * (60636292123 : Int) * (5106061271398785597905625 : Int) = (3676759922425791847129 : Int) * 2259659547675 * 2259659547675 := rfl
  have hBridge36 : (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) = N3.frac (3676759922425791847129) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G032082F00LogY ^ 2) = (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogY) := pow_two q11EdgeS000G032082F00LogY
  have hBridge38 : (q11EdgeS000G032082F00LogY ^ 2) = N3.frac (3676759922425791847129) (5106061271398785597905625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5106061271398785597905625 - (3676759922425791847129 : Int) * 1) * (5106061271398785597905625 : Int) = (5102384511476359806058496 : Int) * 1 * 5106061271398785597905625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G032082F00LogY ^ 2)) = N3.frac (5102384511476359806058496) (5106061271398785597905625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40045999949520551384038124188927677211819076263902352554923143871438100041953971632613869708779704417056962750199635414946739434604227050773958861827850341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5106061271398785597905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40017163725307455180512632461318650599054909065408893930770954197297813999931535799307554346659052839588302917051127178775398992050724536320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5102384511476359806058496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (149804298513747497848055500801348544063644840480396459144995187989580150357265025115693572687646340168338157778649168536863110982999400860683 : Int) * 5106061271398785597905625 * (40017163725307455180512632461318650599054909065408893930770954197297813999931535799307554346659052839588302917051127178775398992050724536320000000000000000000000 : Int) = (149804298513747497848055500801348544063644840480396459144995187989580150357265025115693572687646340168338157778649168536863110982999400860683 : Int) * 40045999949520551384038124188927677211819076263902352554923143871438100041953971632613869708779704417056962750199635414946739434604227050773958861827850341796875 * (5102384511476359806058496 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogP6) / ((1 : Rat) - (q11EdgeS000G032082F00LogY ^ 2))) = N3.frac (149804298513747497848055500801348544063644840480396459144995187989580150357265025115693572687646340168338157778649168536863110982999400860683) (40017163725307455180512632461318650599054909065408893930770954197297813999931535799307554346659052839588302917051127178775398992050724536320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40017163725307455180512632461318650599054909065408893930770954197297813999931535799307554346659052839588302917051127178775398992050724536320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20008581862653727590256316230659325299527454532704446965385477098648906999965767899653777173329526419794151458525563589387699496025362268160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (149804298513747497848055500801348544063644840480396459144995187989580150357265025115693572687646340168338157778649168536863110982999400860683 : Int) * (20008581862653727590256316230659325299527454532704446965385477098648906999965767899653777173329526419794151458525563589387699496025362268160000000000000000000000 : Int) = (149804298513747497848055500801348544063644840480396459144995187989580150357265025115693572687646340168338157778649168536863110982999400860683 : Int) * 1 * 40017163725307455180512632461318650599054909065408893930770954197297813999931535799307554346659052839588302917051127178775398992050724536320000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogP6) / ((1 : Rat) - (q11EdgeS000G032082F00LogY ^ 2)))) = N3.frac (149804298513747497848055500801348544063644840480396459144995187989580150357265025115693572687646340168338157778649168536863110982999400860683) (20008581862653727590256316230659325299527454532704446965385477098648906999965767899653777173329526419794151458525563589387699496025362268160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G032082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G032082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G032082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G032082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((290036979975 : Int) * 1099511627776 - (1160147919899 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G032082F00LogUp - q11EdgeS000G032082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160147919899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160147919899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160147919899 : Int) = (1 : Int) * 1099511627776 * (1160147919899 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G032082F00LogUp - q11EdgeS000G032082F00LogDown) / q11EdgeS000G032082F00LogDown) = N3.frac (1) (1160147919899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20008581862653727590256316230659325299527454532704446965385477098648906999965767899653777173329526419794151458525563589387699496025362268160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (46686691012858697710598071204871759032230727242977042919232779896847449666586791765858813404435561646186353403226315041904632157392511959040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2947101247536620164181054961406933407800981778874227166828462443372524548319074538821760690396932567636367378626457441571338557170041848 : Int) * 20008581862653727590256316230659325299527454532704446965385477098648906999965767899653777173329526419794151458525563589387699496025362268160000000000000000000000 - (149804298513747497848055500801348544063644840480396459144995187989580150357265025115693572687646340168338157778649168536863110982999400860683 : Int) * 54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125) * (46686691012858697710598071204871759032230727242977042919232779896847449666586791765858813404435561646186353403226315041904632157392511959040000000000000000000000 : Int) = (2506207293197251367936954608235142073585746377353276439941119996668499371239100649923254833469901799779729558273676825470205984375788930616155139700564773981841 : Int) * 54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125 * 20008581862653727590256316230659325299527454532704446965385477098648906999965767899653777173329526419794151458525563589387699496025362268160000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogP6) / ((1 : Rat) - (q11EdgeS000G032082F00LogY ^ 2))))) = N3.frac (2506207293197251367936954608235142073585746377353276439941119996668499371239100649923254833469901799779729558273676825470205984375788930616155139700564773981841) (46686691012858697710598071204871759032230727242977042919232779896847449666586791765858813404435561646186353403226315041904632157392511959040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G032082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (46686691012858697710598071204871759032230727242977042919232779896847449666586791765858813404435561646186353403226315041904632157392511959040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (46686691012858697710598071204871759032230727242977042919232779896847449666586791765858813404435561646186353403226315041904632157392511959040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2506207293197251367936954608235142073585746377353276439941119996668499371239100649923254833469901799779729558273676825470205984375788930616155139700564773981841 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 46686691012858697710598071204871759032230727242977042919232779896847449666586791765858813404435561646186353403226315041904632157392511959040000000000000000000000) * (46686691012858697710598071204871759032230727242977042919232779896847449666586791765858813404435561646186353403226315041904632157392511959040000000000000000000000 : Int) = (99588452028906282472210591961304847680882464798131909877967762356762464889766733102392849006619512205539828584698832947970948637525628106320864719771141664820881 : Int) * 46686691012858697710598071204871759032230727242977042919232779896847449666586791765858813404435561646186353403226315041904632157392511959040000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogP6) / ((1 : Rat) - (q11EdgeS000G032082F00LogY ^ 2))))) + ((q11EdgeS000G032082F00LogK : Rat) * L2.lo)) = N3.frac (99588452028906282472210591961304847680882464798131909877967762356762464889766733102392849006619512205539828584698832947970948637525628106320864719771141664820881) (46686691012858697710598071204871759032230727242977042919232779896847449666586791765858813404435561646186353403226315041904632157392511959040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20008581862653727590256316230659325299527454532704446965385477098648906999965767899653777173329526419794151458525563589387699496025362268160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2947101247536620164181054961406933407800981778874227166828462443372524548319074538821760690396932567636367378626457441571338557170041848 : Int) * 20008581862653727590256316230659325299527454532704446965385477098648906999965767899653777173329526419794151458525563589387699496025362268160000000000000000000000 + (149804298513747497848055500801348544063644840480396459144995187989580150357265025115693572687646340168338157778649168536863110982999400860683 : Int) * 54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125) * (28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000 : Int) = (1503724375918350821181624800779578238126003228655741787342877551346209708349446916324777321082283150191779738489615847753470432405691030272909794572737186799017 : Int) * 54899850343913076409290146346699033432433796197470479815679743188800485638013086941646038345334832057020434177267427220108509063720703125 * 20008581862653727590256316230659325299527454532704446965385477098648906999965767899653777173329526419794151458525563589387699496025362268160000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogP6) / ((1 : Rat) - (q11EdgeS000G032082F00LogY ^ 2))))) = N3.frac (1503724375918350821181624800779578238126003228655741787342877551346209708349446916324777321082283150191779738489615847753470432405691030272909794572737186799017) (28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160147919899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1503724375918350821181624800779578238126003228655741787342877551346209708349446916324777321082283150191779738489615847753470432405691030272909794572737186799017 : Int) * 1160147919899 + (1 : Int) * 28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000) * (28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000 : Int) = (1503724375942496030708142664802070427733337754213206238451051873904548023102017984667477752732523088250140064413922297365767061301069077248909794572737186799017 : Int) * 28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000 * 1160147919899 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogP6) / ((1 : Rat) - (q11EdgeS000G032082F00LogY ^ 2))))) + ((q11EdgeS000G032082F00LogUp - q11EdgeS000G032082F00LogDown) / q11EdgeS000G032082F00LogDown)) = N3.frac (1503724375942496030708142664802070427733337754213206238451051873904548023102017984667477752732523088250140064413922297365767061301069077248909794572737186799017) (28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G032082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1503724375942496030708142664802070427733337754213206238451051873904548023102017984667477752732523088250140064413922297365767061301069077248909794572737186799017 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000) * (28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000 : Int) = (59753071217367914693356361120467039447990445334849155467525052598998286011473216459963559666022145556884745344396999981829348089316779949747163880498389842828713 : Int) * 28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogP6) / ((1 : Rat) - (q11EdgeS000G032082F00LogY ^ 2))))) + ((q11EdgeS000G032082F00LogUp - q11EdgeS000G032082F00LogDown) / q11EdgeS000G032082F00LogDown)) + ((q11EdgeS000G032082F00LogK : Rat) * L2.hi)) = N3.frac (59753071217367914693356361120467039447990445334849155467525052598998286011473216459963559666022145556884745344396999981829348089316779949747163880498389842828713) (28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (46686691012858697710598071204871759032230727242977042919232779896847449666586791765858813404435561646186353403226315041904632157392511959040000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345393486290 : Int) * 46686691012858697710598071204871759032230727242977042919232779896847449666586791765858813404435561646186353403226315041904632157392511959040000000000000000000000 ≤ (99588452028906282472210591961304847680882464798131909877967762356762464889766733102392849006619512205539828584698832947970948637525628106320864719771141664820881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2164203364273748298997729598395622261028863117739373420969258514175453751836125338698785192973920547254931348465795477825136544327081025858062077101463784390656 rfl
  have hInt114 : (99588452028906282472210591961304847680882464798131909877967762356762464889766733102392849006619512205539828584698832947970948637525628106320864719771141664820881 : Int) * 1099511627776 < ((2345393486290 : Int)+1) * 46686691012858697710598071204871759032230727242977042919232779896847449666586791765858813404435561646186353403226315041904632157392511959040000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44522487648584949411600341606476136771201864125237669498263521382671995914750666427160028211461641098931422054760519564079495613065430933181937922898536215609343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogP6) / ((1 : Rat) - (q11EdgeS000G032082F00LogY ^ 2))))) + ((q11EdgeS000G032082F00LogK : Rat) * L2.lo))) = N3.frac (2345393486290) 1099511627776 := root129_rdn_cert (2345393486290 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345393486291 : Int)-1) * 28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000 < (59753071217367914693356361120467039447990445334849155467525052598998286011473216459963559666022145556884745344396999981829348089316779949747163880498389842828713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27846461201649485922492323434525935774336341052763768595464907222150642964609162100284772712418622392199269190685345537487586525297668949257358235623030981132287 rfl
  have hInt118 : (59753071217367914693356361120467039447990445334849155467525052598998286011473216459963559666022145556884745344396999981829348089316779949747163880498389842828713 : Int) * 1099511627776 ≤ (2345393486291 : Int) * 28012014607715218626358842722923055419338436345786225751539667938108469799952075059515288042661336987711812041935789025142779294435507175424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165553406065732703866519288397119645002095293022457156074760715957826835342912959230515330242714595512542851250443487655192769137838226166641764376969018867712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogP6) / ((1 : Rat) - (q11EdgeS000G032082F00LogY ^ 2))))) + ((q11EdgeS000G032082F00LogUp - q11EdgeS000G032082F00LogDown) / q11EdgeS000G032082F00LogDown)) + ((q11EdgeS000G032082F00LogK : Rat) * L2.hi))) = N3.frac (2345393486291) 1099511627776 := root129_rup_cert (2345393486291 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G032082F00LogPositive.lo = N3.frac (1172696743145) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G032082F00LogPositive.hi = N3.frac (2345393486291) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345393486290 : Int) * 549755813888 = (1172696743145 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogP6) / ((1 : Rat) - (q11EdgeS000G032082F00LogY ^ 2))))) + ((q11EdgeS000G032082F00LogK : Rat) * L2.lo))) = q11EdgeS000G032082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345393486291 : Int) * 1099511627776 = (2345393486291 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082F00LogY * q11EdgeS000G032082F00LogP6) / ((1 : Rat) - (q11EdgeS000G032082F00LogY ^ 2))))) + ((q11EdgeS000G032082F00LogUp - q11EdgeS000G032082F00LogDown) / q11EdgeS000G032082F00LogDown)) + ((q11EdgeS000G032082F00LogK : Rat) * L2.hi))) = q11EdgeS000G032082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G032082F00LogValue : QI := ⟨((1172696743145 : Rat) / 549755813888), ((2345393486291 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082F00LogValue_exact : logI q11EdgeS000G032082F00LogArgument = q11EdgeS000G032082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082F00LogArgument q11EdgeS000G032082F00LogK q11EdgeS000G032082F00LogPositive q11EdgeS000G032082F00LogValue q11EdgeS000G032082F00LogK_exact q11EdgeS000G032082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F00LogArgument = N3.frac (192169063924397841318878631645441) (22765644434153587466271376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22765644434153587466271376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22765644434153587466271376562499 rfl
  have hInt7 : (0 : Int) * 22765644434153587466271376562500 < (192169063924397841318878631645441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192169063924397841318878631645440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082F00LogPositive.lo = N3.frac (1172696743145) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G032082F00LogPositive.hi = N3.frac (2345393486291) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G032082F00LogValue.lo = N3.frac (1172696743145) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G032082F00LogValue.hi = N3.frac (2345393486291) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1172696743145 : Int) * 549755813888 = (1172696743145 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G032082F00LogPositive.lo = q11EdgeS000G032082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2345393486291 : Int) * 1099511627776 = (2345393486291 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G032082F00LogPositive.hi = q11EdgeS000G032082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082F00AtanMagnitude : Rat := ((4619944005707507 : Rat) / 90750195312500)
def q11EdgeS000G032082F00AtanReduced : Rat := ((90750195312500 : Rat) / 4619944005707507)
def q11EdgeS000G032082F00AtanRatio : Rat := ((90750195312500 : Rat) / 4619944005707507)
def q11EdgeS000G032082F00AtanDown : Rat := ((21597858079 : Rat) / 1099511627776)
def q11EdgeS000G032082F00AtanUp : Rat := ((674933065 : Rat) / 34359738368)
def q11EdgeS000G032082F00AtanIndex : Nat := 0
theorem q11EdgeS000G032082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082F00AtanArgument = q11EdgeS000G032082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082F00AtanArgument = N3.frac (4619944005707507) (90750195312500) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (90750195312500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90750195312499 rfl
  have hInt5 : (0 : Int) * 90750195312500 ≤ (4619944005707507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4619944005707507 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082F00AtanMagnitude = N3.frac (4619944005707507) (90750195312500) := rfl
  have hInt8 : (90750195312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90750195312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4619944005707507 : Int) * 90750195312500 = (4619944005707507 : Int) * 90750195312500 := rfl
  have hBridge11 : q11EdgeS000G032082F00AtanArgument = q11EdgeS000G032082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082F00AtanMagnitude = q11EdgeS000G032082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G032082F00AtanMagnitude = N3.frac (4619944005707507) (90750195312500) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (90750195312500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90750195312499 rfl
  have hInt5 : (1 : Int) * 90750195312500 < (4619944005707507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4529193810395006 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (90750195312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4619944005707507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4619944005707507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 90750195312500 * (4619944005707507 : Int) = (90750195312500 : Int) * 1 * (4619944005707507 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082F00AtanMagnitude) = N3.frac (90750195312500) (4619944005707507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082F00AtanReduced = N3.frac (90750195312500) (4619944005707507) := rfl
  have hInt14 : (4619944005707507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4619944005707507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (90750195312500 : Int) * 4619944005707507 = (90750195312500 : Int) * 4619944005707507 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082F00AtanMagnitude) = q11EdgeS000G032082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082F00AtanIndex_exact : atIdx q11EdgeS000G032082F00AtanReduced = q11EdgeS000G032082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G032082F00AtanReduced = N3.frac (90750195312500) (4619944005707507) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4619944005707507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619944005707506 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (90750195312500 : Int) * 8 < (1 : Int) * 4619944005707507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3893942443207506 rfl
  have hBridge13 : q11EdgeS000G032082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082F00AtanIndex]
theorem q11EdgeS000G032082F00AtanRatio_exact : (q11EdgeS000G032082F00AtanReduced - (q11EdgeS000G032082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082F00AtanReduced * ((q11EdgeS000G032082F00AtanIndex : Rat) / 4)) = q11EdgeS000G032082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G032082F00AtanReduced = N3.frac (90750195312500) (4619944005707507) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4619944005707507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4619944005707507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((90750195312500 : Int) * 1 - (0 : Int) * 4619944005707507) * (4619944005707507 : Int) = (90750195312500 : Int) * 4619944005707507 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082F00AtanReduced - ((q11EdgeS000G032082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (90750195312500) (4619944005707507) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4619944005707507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90750195312500 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4619944005707507 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082F00AtanReduced * ((q11EdgeS000G032082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082F00AtanReduced * ((q11EdgeS000G032082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4619944005707507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4619944005707507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (90750195312500 : Int) * 1 * (4619944005707507 : Int) = (90750195312500 : Int) * 4619944005707507 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082F00AtanReduced - ((q11EdgeS000G032082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082F00AtanReduced * ((q11EdgeS000G032082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (90750195312500) (4619944005707507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082F00AtanRatio = N3.frac (90750195312500) (4619944005707507) := rfl
  have hInt35 : (4619944005707507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4619944005707507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (90750195312500 : Int) * 4619944005707507 = (90750195312500 : Int) * 4619944005707507 := rfl
  have hBridge38 : ((q11EdgeS000G032082F00AtanReduced - ((q11EdgeS000G032082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082F00AtanReduced * ((q11EdgeS000G032082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082F00AtanDown_exact : rdn q11EdgeS000G032082F00AtanRatio = q11EdgeS000G032082F00AtanDown := by
  have hBridge1 : q11EdgeS000G032082F00AtanRatio = N3.frac (90750195312500) (4619944005707507) := rfl
  have hInt2 : 0 < (4619944005707507 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21597858079 : Int) * 4619944005707507 ≤ (90750195312500 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 839297829100947 rfl
  have hInt4 : (90750195312500 : Int) * 1099511627776 < ((21597858079 : Int)+1) * 4619944005707507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3780646176606559 rfl
  have hBridge5 : (rdn q11EdgeS000G032082F00AtanRatio) = N3.frac (21597858079) 1099511627776 := root129_rdn_cert (21597858079 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21597858079 : Int) * 1099511627776 = (21597858079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082F00AtanRatio) = q11EdgeS000G032082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082F00AtanUp_exact : rup q11EdgeS000G032082F00AtanRatio = q11EdgeS000G032082F00AtanUp := by
  have hBridge1 : q11EdgeS000G032082F00AtanRatio = N3.frac (90750195312500) (4619944005707507) := rfl
  have hInt2 : 0 < (4619944005707507 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21597858080 : Int)-1) * 4619944005707507 < (90750195312500 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839297829100946 rfl
  have hInt4 : (90750195312500 : Int) * 1099511627776 ≤ (21597858080 : Int) * 4619944005707507 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3780646176606560 rfl
  have hBridge5 : (rup q11EdgeS000G032082F00AtanRatio) = N3.frac (21597858080) 1099511627776 := root129_rup_cert (21597858080 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082F00AtanUp = N3.frac (674933065) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21597858080 : Int) * 34359738368 = (674933065 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082F00AtanRatio) = q11EdgeS000G032082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082F00AtanH0 : Rat := ((1278049326904655275442829703344899990686486975203250757317402400665413594351576966762481608709714505751320468536590448289299 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G032082F00AtanH1 : Rat := ((352356289916150786555262369473705983338475478046110312298111168387800816841286897081498381349870381 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G032082F00AtanH2 : Rat := ((174869664908759560417486485833498316374809800049790779533895015473347498899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G032082F00AtanH3 : Rat := ((144645253611940178797049373803832387272132996885695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G032082F00AtanH4 : Rat := ((13293985808498515291635767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G032082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082F00AtanP1 : Rat := ((466467473600625570241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G032082F00AtanP2 : Rat := ((217591903927350313299757617613326424798081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G032082F00AtanP3 : Rat := ((101499545700941137606885896762425593945773188654534203907507521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G032082F00AtanP4 : Rat := ((47346236654729248697059542487618639989561446408845978756080236821550108221621282561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G032082F00AtanP5 : Rat := ((22085479396828886528417998542868494750183987610430538593382309072500495011910062747415183596742413867201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G032082F00AtanP6 : Rat := ((10302157777497438569081093166241692143850387728903414177866141438125287115046709501341455498475820625128529772051426671565441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G032082F00AtanH6_exact : hsum (-q11EdgeS000G032082F00AtanDown ^ 2) 6 0 = q11EdgeS000G032082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21597858079 : Int) * (21597858079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00AtanDown ^ 2) = (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) := pow_two q11EdgeS000G032082F00AtanDown
  have hBridge8 : (q11EdgeS000G032082F00AtanDown ^ 2) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F00AtanDown ^ 2)) = N3.frac (-466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082F00AtanH5_exact : hsum (-q11EdgeS000G032082F00AtanDown ^ 2) 5 1 = q11EdgeS000G032082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21597858079 : Int) * (21597858079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00AtanDown ^ 2) = (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) := pow_two q11EdgeS000G032082F00AtanDown
  have hBridge8 : (q11EdgeS000G032082F00AtanDown ^ 2) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F00AtanDown ^ 2)) = N3.frac (-466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-466467473600625570241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH6)) = q11EdgeS000G032082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F00AtanDown ^ 2) 5 0 q11EdgeS000G032082F00AtanH6 q11EdgeS000G032082F00AtanH5 q11EdgeS000G032082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b30f3e2285ec3715 : q11EdgeS000G032082F00AtanH4 = N3.frac (13293985808498515291635767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanH4_exact : hsum (-q11EdgeS000G032082F00AtanDown ^ 2) 4 2 = q11EdgeS000G032082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21597858079 : Int) * (21597858079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00AtanDown ^ 2) = (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) := pow_two q11EdgeS000G032082F00AtanDown
  have hBridge8 : (q11EdgeS000G032082F00AtanDown ^ 2) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F00AtanDown ^ 2)) = N3.frac (-466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F00AtanH4 = N3.frac (13293985808498515291635767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b30f3e2285ec3715
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-466467473600625570241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-466467473600625570241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH5) = N3.frac (-466467473600625570241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-466467473600625570241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293985808498515291635767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH5)) = N3.frac (13293985808498515291635767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293985808498515291635767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293985808498515291635767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH5)) = q11EdgeS000G032082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F00AtanDown ^ 2) 4 1 q11EdgeS000G032082F00AtanH5 q11EdgeS000G032082F00AtanH4 q11EdgeS000G032082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_385b1ee0b114e4af : q11EdgeS000G032082F00AtanH3 = N3.frac (144645253611940178797049373803832387272132996885695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanH3_exact : hsum (-q11EdgeS000G032082F00AtanDown ^ 2) 3 3 = q11EdgeS000G032082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21597858079 : Int) * (21597858079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00AtanDown ^ 2) = (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) := pow_two q11EdgeS000G032082F00AtanDown
  have hBridge8 : (q11EdgeS000G032082F00AtanDown ^ 2) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F00AtanDown ^ 2)) = N3.frac (-466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F00AtanH3 = N3.frac (144645253611940178797049373803832387272132996885695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_385b1ee0b114e4af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F00AtanH4 = N3.frac (13293985808498515291635767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b30f3e2285ec3715
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-466467473600625570241 : Int) * (13293985808498515291635767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6201211974172872159346376439947381972046409847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH4) = N3.frac (-6201211974172872159346376439947381972046409847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6201211974172872159346376439947381972046409847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144645253611940178797049373803832387272132996885695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH4)) = N3.frac (144645253611940178797049373803832387272132996885695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144645253611940178797049373803832387272132996885695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144645253611940178797049373803832387272132996885695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH4)) = q11EdgeS000G032082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F00AtanDown ^ 2) 3 2 q11EdgeS000G032082F00AtanH4 q11EdgeS000G032082F00AtanH3 q11EdgeS000G032082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e413752ac4828eba : q11EdgeS000G032082F00AtanH2 = N3.frac (174869664908759560417486485833498316374809800049790779533895015473347498899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanH2_exact : hsum (-q11EdgeS000G032082F00AtanDown ^ 2) 2 4 = q11EdgeS000G032082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21597858079 : Int) * (21597858079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00AtanDown ^ 2) = (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) := pow_two q11EdgeS000G032082F00AtanDown
  have hBridge8 : (q11EdgeS000G032082F00AtanDown ^ 2) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F00AtanDown ^ 2)) = N3.frac (-466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F00AtanH2 = N3.frac (174869664908759560417486485833498316374809800049790779533895015473347498899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e413752ac4828eba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F00AtanH3 = N3.frac (144645253611940178797049373803832387272132996885695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_385b1ee0b114e4af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-466467473600625570241 : Int) * (144645253611940178797049373803832387272132996885695 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-9638900860097642251993348010123338422221148179099464028799690924371785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH3) = N3.frac (-9638900860097642251993348010123338422221148179099464028799690924371785) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-9638900860097642251993348010123338422221148179099464028799690924371785 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174869664908759560417486485833498316374809800049790779533895015473347498899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH3)) = N3.frac (174869664908759560417486485833498316374809800049790779533895015473347498899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174869664908759560417486485833498316374809800049790779533895015473347498899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174869664908759560417486485833498316374809800049790779533895015473347498899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH3)) = q11EdgeS000G032082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F00AtanDown ^ 2) 2 3 q11EdgeS000G032082F00AtanH3 q11EdgeS000G032082F00AtanH2 q11EdgeS000G032082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2d168497ec39606d : q11EdgeS000G032082F00AtanH1 = N3.frac (352356289916150786555262369473705983338475478046110312298111168387800816841286897081498381349870381) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanH1_exact : hsum (-q11EdgeS000G032082F00AtanDown ^ 2) 1 5 = q11EdgeS000G032082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21597858079 : Int) * (21597858079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00AtanDown ^ 2) = (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) := pow_two q11EdgeS000G032082F00AtanDown
  have hBridge8 : (q11EdgeS000G032082F00AtanDown ^ 2) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F00AtanDown ^ 2)) = N3.frac (-466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F00AtanH1 = N3.frac (352356289916150786555262369473705983338475478046110312298111168387800816841286897081498381349870381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2d168497ec39606d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F00AtanH2 = N3.frac (174869664908759560417486485833498316374809800049790779533895015473347498899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e413752ac4828eba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-466467473600625570241 : Int) * (174869664908759560417486485833498316374809800049790779533895015473347498899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-81571010799377039916212044270115570970768142737394743150696902865437912518793672290362994664659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH2) = N3.frac (-81571010799377039916212044270115570970768142737394743150696902865437912518793672290362994664659) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-81571010799377039916212044270115570970768142737394743150696902865437912518793672290362994664659 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352356289916150786555262369473705983338475478046110312298111168387800816841286897081498381349870381 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH2)) = N3.frac (352356289916150786555262369473705983338475478046110312298111168387800816841286897081498381349870381) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352356289916150786555262369473705983338475478046110312298111168387800816841286897081498381349870381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352356289916150786555262369473705983338475478046110312298111168387800816841286897081498381349870381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH2)) = q11EdgeS000G032082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F00AtanDown ^ 2) 1 4 q11EdgeS000G032082F00AtanH2 q11EdgeS000G032082F00AtanH1 q11EdgeS000G032082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fd308b75229bc375 : q11EdgeS000G032082F00AtanH0 = N3.frac (1278049326904655275442829703344899990686486975203250757317402400665413594351576966762481608709714505751320468536590448289299) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanH0_exact : hsum (-q11EdgeS000G032082F00AtanDown ^ 2) 0 6 = q11EdgeS000G032082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21597858079 : Int) * (21597858079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F00AtanDown ^ 2) = (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) := pow_two q11EdgeS000G032082F00AtanDown
  have hBridge8 : (q11EdgeS000G032082F00AtanDown ^ 2) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F00AtanDown ^ 2)) = N3.frac (-466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F00AtanH0 = N3.frac (1278049326904655275442829703344899990686486975203250757317402400665413594351576966762481608709714505751320468536590448289299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd308b75229bc375
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F00AtanH1 = N3.frac (352356289916150786555262369473705983338475478046110312298111168387800816841286897081498381349870381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2d168497ec39606d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-466467473600625570241 : Int) * (352356289916150786555262369473705983338475478046110312298111168387800816841286897081498381349870381 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-164362748364476436850286796590887106717392247214881533773980822206978546759424579192841163953720809451601589919560931821 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH1) = N3.frac (-164362748364476436850286796590887106717392247214881533773980822206978546759424579192841163953720809451601589919560931821) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-164362748364476436850286796590887106717392247214881533773980822206978546759424579192841163953720809451601589919560931821 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278049326904655275442829703344899990686486975203250757317402400665413594351576966762481608709714505751320468536590448289299 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH1)) = N3.frac (1278049326904655275442829703344899990686486975203250757317402400665413594351576966762481608709714505751320468536590448289299) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278049326904655275442829703344899990686486975203250757317402400665413594351576966762481608709714505751320468536590448289299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278049326904655275442829703344899990686486975203250757317402400665413594351576966762481608709714505751320468536590448289299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082F00AtanDown ^ 2)) * q11EdgeS000G032082F00AtanH1)) = q11EdgeS000G032082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F00AtanDown ^ 2) 0 5 q11EdgeS000G032082F00AtanH1 q11EdgeS000G032082F00AtanH0 q11EdgeS000G032082F00AtanH1_exact hBridge33
theorem q11EdgeS000G032082F00AtanP0_exact : (q11EdgeS000G032082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G032082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0cefa1ea55435f65 : q11EdgeS000G032082F00AtanP1 = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanP1_exact : (q11EdgeS000G032082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G032082F00AtanP1 = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cefa1ea55435f65
  have hBridge2 : q11EdgeS000G032082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21597858079 : Int) * (21597858079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F00AtanDown ^ 2) = (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) := pow_two q11EdgeS000G032082F00AtanDown
  have hBridge10 : (q11EdgeS000G032082F00AtanDown ^ 2) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (466467473600625570241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F00AtanP0 * (q11EdgeS000G032082F00AtanDown ^ 2)) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (466467473600625570241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (466467473600625570241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F00AtanP0 * (q11EdgeS000G032082F00AtanDown ^ 2)) = q11EdgeS000G032082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F00AtanDown ^ 2) 0 q11EdgeS000G032082F00AtanP0 q11EdgeS000G032082F00AtanP1 q11EdgeS000G032082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_18cb7fa02398a698 : q11EdgeS000G032082F00AtanP2 = N3.frac (217591903927350313299757617613326424798081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanP2_exact : (q11EdgeS000G032082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G032082F00AtanP2 = N3.frac (217591903927350313299757617613326424798081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_18cb7fa02398a698
  have hBridge2 : q11EdgeS000G032082F00AtanP1 = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cefa1ea55435f65
  have hBridge3 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21597858079 : Int) * (21597858079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F00AtanDown ^ 2) = (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) := pow_two q11EdgeS000G032082F00AtanDown
  have hBridge10 : (q11EdgeS000G032082F00AtanDown ^ 2) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (466467473600625570241 : Int) * (466467473600625570241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (217591903927350313299757617613326424798081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F00AtanP1 * (q11EdgeS000G032082F00AtanDown ^ 2)) = N3.frac (217591903927350313299757617613326424798081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217591903927350313299757617613326424798081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (217591903927350313299757617613326424798081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F00AtanP1 * (q11EdgeS000G032082F00AtanDown ^ 2)) = q11EdgeS000G032082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F00AtanDown ^ 2) 1 q11EdgeS000G032082F00AtanP1 q11EdgeS000G032082F00AtanP2 q11EdgeS000G032082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87224489bcf91c86 : q11EdgeS000G032082F00AtanP3 = N3.frac (101499545700941137606885896762425593945773188654534203907507521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanP3_exact : (q11EdgeS000G032082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G032082F00AtanP3 = N3.frac (101499545700941137606885896762425593945773188654534203907507521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87224489bcf91c86
  have hBridge2 : q11EdgeS000G032082F00AtanP2 = N3.frac (217591903927350313299757617613326424798081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_18cb7fa02398a698
  have hBridge3 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21597858079 : Int) * (21597858079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F00AtanDown ^ 2) = (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) := pow_two q11EdgeS000G032082F00AtanDown
  have hBridge10 : (q11EdgeS000G032082F00AtanDown ^ 2) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217591903927350313299757617613326424798081 : Int) * (466467473600625570241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (101499545700941137606885896762425593945773188654534203907507521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F00AtanP2 * (q11EdgeS000G032082F00AtanDown ^ 2)) = N3.frac (101499545700941137606885896762425593945773188654534203907507521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101499545700941137606885896762425593945773188654534203907507521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (101499545700941137606885896762425593945773188654534203907507521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F00AtanP2 * (q11EdgeS000G032082F00AtanDown ^ 2)) = q11EdgeS000G032082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F00AtanDown ^ 2) 2 q11EdgeS000G032082F00AtanP2 q11EdgeS000G032082F00AtanP3 q11EdgeS000G032082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c4d7bd74abc5cbb7 : q11EdgeS000G032082F00AtanP4 = N3.frac (47346236654729248697059542487618639989561446408845978756080236821550108221621282561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanP4_exact : (q11EdgeS000G032082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G032082F00AtanP4 = N3.frac (47346236654729248697059542487618639989561446408845978756080236821550108221621282561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4d7bd74abc5cbb7
  have hBridge2 : q11EdgeS000G032082F00AtanP3 = N3.frac (101499545700941137606885896762425593945773188654534203907507521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87224489bcf91c86
  have hBridge3 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21597858079 : Int) * (21597858079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F00AtanDown ^ 2) = (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) := pow_two q11EdgeS000G032082F00AtanDown
  have hBridge10 : (q11EdgeS000G032082F00AtanDown ^ 2) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101499545700941137606885896762425593945773188654534203907507521 : Int) * (466467473600625570241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (47346236654729248697059542487618639989561446408845978756080236821550108221621282561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F00AtanP3 * (q11EdgeS000G032082F00AtanDown ^ 2)) = N3.frac (47346236654729248697059542487618639989561446408845978756080236821550108221621282561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47346236654729248697059542487618639989561446408845978756080236821550108221621282561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (47346236654729248697059542487618639989561446408845978756080236821550108221621282561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F00AtanP3 * (q11EdgeS000G032082F00AtanDown ^ 2)) = q11EdgeS000G032082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F00AtanDown ^ 2) 3 q11EdgeS000G032082F00AtanP3 q11EdgeS000G032082F00AtanP4 q11EdgeS000G032082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1b22e326a3184541 : q11EdgeS000G032082F00AtanP5 = N3.frac (22085479396828886528417998542868494750183987610430538593382309072500495011910062747415183596742413867201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanP5_exact : (q11EdgeS000G032082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G032082F00AtanP5 = N3.frac (22085479396828886528417998542868494750183987610430538593382309072500495011910062747415183596742413867201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b22e326a3184541
  have hBridge2 : q11EdgeS000G032082F00AtanP4 = N3.frac (47346236654729248697059542487618639989561446408845978756080236821550108221621282561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4d7bd74abc5cbb7
  have hBridge3 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21597858079 : Int) * (21597858079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F00AtanDown ^ 2) = (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) := pow_two q11EdgeS000G032082F00AtanDown
  have hBridge10 : (q11EdgeS000G032082F00AtanDown ^ 2) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47346236654729248697059542487618639989561446408845978756080236821550108221621282561 : Int) * (466467473600625570241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (22085479396828886528417998542868494750183987610430538593382309072500495011910062747415183596742413867201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F00AtanP4 * (q11EdgeS000G032082F00AtanDown ^ 2)) = N3.frac (22085479396828886528417998542868494750183987610430538593382309072500495011910062747415183596742413867201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22085479396828886528417998542868494750183987610430538593382309072500495011910062747415183596742413867201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (22085479396828886528417998542868494750183987610430538593382309072500495011910062747415183596742413867201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F00AtanP4 * (q11EdgeS000G032082F00AtanDown ^ 2)) = q11EdgeS000G032082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F00AtanDown ^ 2) 4 q11EdgeS000G032082F00AtanP4 q11EdgeS000G032082F00AtanP5 q11EdgeS000G032082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0362570c7a2380a5 : q11EdgeS000G032082F00AtanP6 = N3.frac (10302157777497438569081093166241692143850387728903414177866141438125287115046709501341455498475820625128529772051426671565441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanP6_exact : (q11EdgeS000G032082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G032082F00AtanP6 = N3.frac (10302157777497438569081093166241692143850387728903414177866141438125287115046709501341455498475820625128529772051426671565441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0362570c7a2380a5
  have hBridge2 : q11EdgeS000G032082F00AtanP5 = N3.frac (22085479396828886528417998542868494750183987610430538593382309072500495011910062747415183596742413867201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b22e326a3184541
  have hBridge3 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21597858079 : Int) * (21597858079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (466467473600625570241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F00AtanDown ^ 2) = (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanDown) := pow_two q11EdgeS000G032082F00AtanDown
  have hBridge10 : (q11EdgeS000G032082F00AtanDown ^ 2) = N3.frac (466467473600625570241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22085479396828886528417998542868494750183987610430538593382309072500495011910062747415183596742413867201 : Int) * (466467473600625570241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10302157777497438569081093166241692143850387728903414177866141438125287115046709501341455498475820625128529772051426671565441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F00AtanP5 * (q11EdgeS000G032082F00AtanDown ^ 2)) = N3.frac (10302157777497438569081093166241692143850387728903414177866141438125287115046709501341455498475820625128529772051426671565441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10302157777497438569081093166241692143850387728903414177866141438125287115046709501341455498475820625128529772051426671565441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10302157777497438569081093166241692143850387728903414177866141438125287115046709501341455498475820625128529772051426671565441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F00AtanP5 * (q11EdgeS000G032082F00AtanDown ^ 2)) = q11EdgeS000G032082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F00AtanDown ^ 2) 5 q11EdgeS000G032082F00AtanP5 q11EdgeS000G032082F00AtanP6 q11EdgeS000G032082F00AtanP5_exact hBridge19
def q11EdgeS000G032082F00AtanSeries : QI := ⟨((433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543 : Rat) / (6435 * 2 ^ 520)), ((433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G032082F00AtanShifted : QI := ⟨((433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543 : Rat) / (6435 * 2 ^ 520)), ((433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G032082F00AtanPositive : QI := ⟨((653479211310717588194781725641299302075445142266165705225726280563567586316017402191880986762870620109796213020888753403248452485211247672002114912977597209151124768749093651 : Rat) / (122737884521484375 * 2 ^ 520)), ((653479211311100745009966149504947940975135987340389878592337751029692012205678765532848817209690050434869998870142794267809368378852182464173039030637655729477830409163013357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G032082F00AtanValue : QI := ⟨((213189218165 : Rat) / 137438953472), ((852756872661 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_772eb082efe0094a : q11EdgeS000G032082F00AtanSeries.lo = N3.frac (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1318cf0c1339a75b : q11EdgeS000G032082F00AtanSeries.hi = N3.frac (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanSeries_exact : atser q11EdgeS000G032082F00AtanRatio = q11EdgeS000G032082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082F00AtanRatio q11EdgeS000G032082F00AtanDown q11EdgeS000G032082F00AtanUp q11EdgeS000G032082F00AtanH0 q11EdgeS000G032082F00AtanP6 q11EdgeS000G032082F00AtanSeries
    q11EdgeS000G032082F00AtanDown_exact q11EdgeS000G032082F00AtanUp_exact q11EdgeS000G032082F00AtanH0_exact q11EdgeS000G032082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F00AtanDown = N3.frac (21597858079) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G032082F00AtanUp = N3.frac (674933065) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G032082F00AtanH0 = N3.frac (1278049326904655275442829703344899990686486975203250757317402400665413594351576966762481608709714505751320468536590448289299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd308b75229bc375
  have hBridge7 : q11EdgeS000G032082F00AtanP6 = N3.frac (10302157777497438569081093166241692143850387728903414177866141438125287115046709501341455498475820625128529772051426671565441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0362570c7a2380a5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21597858079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21597858079 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (21597858079 : Int) * (1278049326904655275442829703344899990686486975203250757317402400665413594351576966762481608709714505751320468536590448289299 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (27603127980448221003432889811008821587295167473521802035990527806505497974642635357981377886760024203824648746301065320699268136396621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanH0) = N3.frac (27603127980448221003432889811008821587295167473521802035990527806505497974642635357981377886760024203824648746301065320699268136396621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21597858079 : Int) * (10302157777497438569081093166241692143850387728903414177866141438125287115046709501341455498475820625128529772051426671565441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (222504541585855738001034287646664820735689926777979065712109385839970910931906177265913615975374974674587047150692933941945739479047839 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanP6) = N3.frac (222504541585855738001034287646664820735689926777979065712109385839970910931906177265913615975374974674587047150692933941945739479047839) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (222504541585855738001034287646664820735689926777979065712109385839970910931906177265913615975374974674587047150692933941945739479047839 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (222504541585855738001034287646664820735689926777979065712109385839970910931906177265913615975374974674587047150692933941945739479047839 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanP6) / (13 : Rat)) = N3.frac (222504541585855738001034287646664820735689926777979065712109385839970910931906177265913615975374974674587047150692933941945739479047839) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((27603127980448221003432889811008821587295167473521802035990527806505497974642635357981377886760024203824648746301065320699268136396621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (222504541585855738001034287646664820735689926777979065712109385839970910931906177265913615975374974674587047150692933941945739479047839 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanH0) - ((q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanP6) / (13 : Rat))) = N3.frac (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((27603127980448221003432889811008821587295167473521802035990527806505497974642635357981377886760024203824648746301065320699268136396621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (222504541585855738001034287646664820735689926777979065712109385839970910931906177265913615975374974674587047150692933941945739479047839 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (433811743529981301336909526877918076563521188980278991047306093623143634185851442659750058320416204717865078075335391161859153910601532721495361543460093687153 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanH0) + ((q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanP6) / (13 : Rat))) = N3.frac (433811743529981301336909526877918076563521188980278991047306093623143634185851442659750058320416204717865078075335391161859153910601532721495361543460093687153) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((674933065 : Int) * 1099511627776 - (21597858079 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G032082F00AtanUp - q11EdgeS000G032082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((433811743529981301336909526877918076563521188980278991047306093623143634185851442659750058320416204717865078075335391161859153910601532721495361543460093687153 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanH0) + ((q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G032082F00AtanUp - q11EdgeS000G032082F00AtanDown)) = N3.frac (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082F00AtanSeries.lo = N3.frac (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_772eb082efe0094a
  have hBridge52 : q11EdgeS000G032082F00AtanSeries.hi = N3.frac (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1318cf0c1339a75b
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanH0) - ((q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanP6) / (13 : Rat))) = q11EdgeS000G032082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanH0) + ((q11EdgeS000G032082F00AtanDown * q11EdgeS000G032082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G032082F00AtanUp - q11EdgeS000G032082F00AtanDown)) = q11EdgeS000G032082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cd1fb5d06700e882 : q11EdgeS000G032082F00AtanShifted.lo = N3.frac (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1471e57e891a89a2 : q11EdgeS000G032082F00AtanShifted.hi = N3.frac (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanShifted_exact : atanS q11EdgeS000G032082F00AtanReduced = q11EdgeS000G032082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082F00AtanReduced q11EdgeS000G032082F00AtanRatio q11EdgeS000G032082F00AtanIndex q11EdgeS000G032082F00AtanSeries q11EdgeS000G032082F00AtanShifted
    q11EdgeS000G032082F00AtanIndex_exact q11EdgeS000G032082F00AtanRatio_exact q11EdgeS000G032082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F00AtanSeries.lo = N3.frac (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_772eb082efe0094a
  have hBridge5 : q11EdgeS000G032082F00AtanSeries.hi = N3.frac (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1318cf0c1339a75b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082F00AtanSeries.lo) = N3.frac (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082F00AtanSeries.hi) = N3.frac (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082F00AtanShifted.lo = N3.frac (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd1fb5d06700e882
  have hBridge17 : q11EdgeS000G032082F00AtanShifted.hi = N3.frac (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1471e57e891a89a2
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082F00AtanSeries.lo) = q11EdgeS000G032082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082F00AtanSeries.hi) = q11EdgeS000G032082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5b564422c7403243 : q11EdgeS000G032082F00AtanPositive.lo = N3.frac (653479211310717588194781725641299302075445142266165705225726280563567586316017402191880986762870620109796213020888753403248452485211247672002114912977597209151124768749093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_471ab3987603e5bc : q11EdgeS000G032082F00AtanPositive.hi = N3.frac (653479211311100745009966149504947940975135987340389878592337751029692012205678765532848817209690050434869998870142794267809368378852182464173039030637655729477830409163013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F00AtanPositive_exact : atanP q11EdgeS000G032082F00AtanMagnitude = q11EdgeS000G032082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082F00AtanMagnitude q11EdgeS000G032082F00AtanReduced q11EdgeS000G032082F00AtanShifted q11EdgeS000G032082F00AtanPositive
    q11EdgeS000G032082F00AtanReduced_exact q11EdgeS000G032082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F00AtanMagnitude = N3.frac (4619944005707507) (90750195312500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (90750195312500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90750195312499 rfl
  have hInt7 : (1 : Int) * 90750195312500 < (4619944005707507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4529193810395006 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082F00AtanShifted.lo = N3.frac (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd1fb5d06700e882
  have hBridge24 : q11EdgeS000G032082F00AtanShifted.hi = N3.frac (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1471e57e891a89a2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (433811743550069753258192936886858654737240214157771220095355182978922309221040709799055250085890374491078648909748877463625405528933740444991581659406070969713 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (653479211310717588194781725641299302075445142266165705225726280563567586316017402191880986762870620109796213020888753403248452485211247672002114912977597209151124768749093651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082F00AtanShifted.hi) = N3.frac (653479211310717588194781725641299302075445142266165705225726280563567586316017402191880986762870620109796213020888753403248452485211247672002114912977597209151124768749093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (433811743529981301336689247381748079382900165035508792874777760595633434910796454367768487118593617602371823595519769936931312733922346716892835261375836326543 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (653479211311100745009966149504947940975135987340389878592337751029692012205678765532848817209690050434869998870142794267809368378852182464173039030637655729477830409163013357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082F00AtanShifted.lo) = N3.frac (653479211311100745009966149504947940975135987340389878592337751029692012205678765532848817209690050434869998870142794267809368378852182464173039030637655729477830409163013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082F00AtanPositive.lo = N3.frac (653479211310717588194781725641299302075445142266165705225726280563567586316017402191880986762870620109796213020888753403248452485211247672002114912977597209151124768749093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b564422c7403243
  have hBridge46 : q11EdgeS000G032082F00AtanPositive.hi = N3.frac (653479211311100745009966149504947940975135987340389878592337751029692012205678765532848817209690050434869998870142794267809368378852182464173039030637655729477830409163013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_471ab3987603e5bc
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (653479211310717588194781725641299302075445142266165705225726280563567586316017402191880986762870620109796213020888753403248452485211247672002114912977597209151124768749093651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (653479211310717588194781725641299302075445142266165705225726280563567586316017402191880986762870620109796213020888753403248452485211247672002114912977597209151124768749093651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082F00AtanShifted.hi) = q11EdgeS000G032082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (653479211311100745009966149504947940975135987340389878592337751029692012205678765532848817209690050434869998870142794267809368378852182464173039030637655729477830409163013357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (653479211311100745009966149504947940975135987340389878592337751029692012205678765532848817209690050434869998870142794267809368378852182464173039030637655729477830409163013357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082F00AtanShifted.lo) = q11EdgeS000G032082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082F00AtanValue_exact : atanI q11EdgeS000G032082F00AtanArgument = q11EdgeS000G032082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082F00AtanArgument q11EdgeS000G032082F00AtanMagnitude q11EdgeS000G032082F00AtanPositive q11EdgeS000G032082F00AtanValue
    q11EdgeS000G032082F00AtanMagnitude_exact q11EdgeS000G032082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F00AtanArgument = N3.frac (4619944005707507) (90750195312500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (90750195312500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90750195312499 rfl
  have hInt7 : (0 : Int) * 90750195312500 ≤ (4619944005707507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4619944005707507 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082F00AtanPositive.lo = N3.frac (653479211310717588194781725641299302075445142266165705225726280563567586316017402191880986762870620109796213020888753403248452485211247672002114912977597209151124768749093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b564422c7403243
  have hBridge10 : q11EdgeS000G032082F00AtanPositive.hi = N3.frac (653479211311100745009966149504947940975135987340389878592337751029692012205678765532848817209690050434869998870142794267809368378852182464173039030637655729477830409163013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_471ab3987603e5bc
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1705513745320 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (653479211310717588194781725641299302075445142266165705225726280563567586316017402191880986762870620109796213020888753403248452485211247672002114912977597209151124768749093651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 388641323318550901120515437472229798148264946546748406541162394373343372021921704306099335951991443254343015731459767347427454709213165161877726873622733668587535535676850176 rfl
  have hInt13 : (653479211310717588194781725641299302075445142266165705225726280563567586316017402191880986762870620109796213020888753403248452485211247672002114912977597209151124768749093651 : Int) * 1099511627776 < ((1705513745320 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32644047917682557550182076509482212742016884778994031865337204700629047575359910907377524930352421770976100515757213791458806208242284924085654627129957531412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G032082F00AtanPositive.lo) = N3.frac (1705513745320) 1099511627776 := root129_rdn_cert (1705513745320 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1705513745322 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (653479211311100745009966149504947940975135987340389878592337751029692012205678765532848817209690050434869998870142794267809368378852182464173039030637655729477830409163013357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 388641325639211318410871954616432437983235513872009869696079771394413528867553050926227713736542684649168925823237771935115094397882752502501837276704144483696921888300204031 rfl
  have hInt17 : (653479211311100745009966149504947940975135987340389878592337751029692012205678765532848817209690050434869998870142794267809368378852182464173039030637655729477830409163013357 : Int) * 1099511627776 ≤ (1705513745322 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32644045597022140259825559365279572907046317453732568710419827679558890729728564287249147145801180376150190423979209203771166519572697583461544224048546716303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G032082F00AtanPositive.hi) = N3.frac (1705513745322) 1099511627776 := root129_rup_cert (1705513745322 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082F00AtanValue.lo = N3.frac (213189218165) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G032082F00AtanValue.hi = N3.frac (852756872661) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705513745320 : Int) * 137438953472 = (213189218165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082F00AtanPositive.lo) = q11EdgeS000G032082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705513745322 : Int) * 549755813888 = (852756872661 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082F00AtanPositive.hi) = q11EdgeS000G032082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082F00 : EV := ⟨⟨((309904943245 : Rat) / 1099511627776), ((19369058953 : Rat) / 68719476736)⟩, ⟨((1172696743145 : Rat) / 1099511627776), ((2345393486291 : Rat) / 2199023255552)⟩, ⟨((213189218165 : Rat) / 137438953472), ((852756872661 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G032082F00AtU_exact : edge q11EdgeS000G032082F00U q11EdgeS000G032082Y = q11EdgeS000G032082F00 := by
  refine q11Edge082_exact q11EdgeS000G032082F00U q11EdgeS000G032082Y q11EdgeS000G032082F00LogArgument q11EdgeS000G032082F00AtanArgument q11EdgeS000G032082F00LogValue q11EdgeS000G032082F00AtanValue q11EdgeS000G032082F00
    q11EdgeS000G032082F00LogArgument_exact q11EdgeS000G032082F00AtanArgument_exact q11EdgeS000G032082F00LogValue_exact q11EdgeS000G032082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F00U = N3.frac (13859832017122521) (4771335707551250) := rfl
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
  have hInt17 : 0 < (4771335707551250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4771335707551249 rfl
  have hInt18 : (0 : Int) * 4771335707551250 ≤ (13859832017122521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13859832017122521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082F00LogValue.lo = N3.frac (1172696743145) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G032082F00LogValue.hi = N3.frac (2345393486291) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1172696743145 : Int) * (1099511627776 : Int) = (1172696743145 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.lo) = N3.frac (1172696743145) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2345393486291 : Int) * (2199023255552 : Int) = (2345393486291 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.hi) = N3.frac (2345393486291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082F00AtanValue.lo = N3.frac (213189218165) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G032082F00AtanValue.hi = N3.frac (852756872661) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1172696743145 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73185115369 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.lo) - (1 : Rat)) = N3.frac (73185115369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13859832017122521 : Int) * (73185115369 : Int) * (5246139090475427582443520000 : Int) = (1014333405168071682793125249 : Int) * 4771335707551250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.lo) - (1 : Rat))) = N3.frac (1014333405168071682793125249) (5246139090475427582443520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (262306954523771379122176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (213189218165 : Int) * (262306954523771379122176 : Int) = (23216355824391507421875 : Int) * 3817068566041 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082F00AtanValue.lo) = N3.frac (23216355824391507421875) (262306954523771379122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (262306954523771379122176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1014333405168071682793125249 : Int) * 262306954523771379122176 + (23216355824391507421875 : Int) * 5246139090475427582443520000) * (5246139090475427582443520000 : Int) = (1478660521655901831230625249 : Int) * 5246139090475427582443520000 * 262306954523771379122176 := rfl
  have hBridge57 : ((q11EdgeS000G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F00AtanValue.lo)) = N3.frac (1478660521655901831230625249) (5246139090475427582443520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2345393486291 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146370230739 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.hi) - (1 : Rat)) = N3.frac (146370230739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (13859832017122521 : Int) * (146370230739 : Int) * (10492278180950855164887040000 : Int) = (2028666810350003197603373019 : Int) * 4771335707551250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.hi) - (1 : Rat))) = N3.frac (2028666810350003197603373019) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (852756872661 : Int) * (1049227818095085516488704 : Int) = (92865423297674929921875 : Int) * 3817068566041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082F00AtanValue.hi) = N3.frac (92865423297674929921875) (1049227818095085516488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2028666810350003197603373019 : Int) * 1049227818095085516488704 + (92865423297674929921875 : Int) * 10492278180950855164887040000) * (10492278180950855164887040000 : Int) = (2957321043326752496822123019 : Int) * 10492278180950855164887040000 * 1049227818095085516488704 := rfl
  have hBridge77 : ((q11EdgeS000G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F00AtanValue.hi)) = N3.frac (2957321043326752496822123019) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5246139090475427582443520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (309904943245 : Int) * 5246139090475427582443520000 ≤ (1478660521655901831230625249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4826616409377376772212916224 rfl
  have hInt80 : (1478660521655901831230625249 : Int) * 1099511627776 < ((309904943245 : Int)+1) * 5246139090475427582443520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419522681098050810230603775 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F00AtanValue.lo))) = N3.frac (309904943245) 1099511627776 := root129_rdn_cert (309904943245 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10492278180950855164887040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((309904943248 : Int)-1) * 10492278180950855164887040000 < (2957321043326752496822123019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5105093658329789382990495743 rfl
  have hInt84 : (2957321043326752496822123019 : Int) * 1099511627776 ≤ (309904943248 : Int) * 10492278180950855164887040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5387184522621065781896544256 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F00AtanValue.hi))) = N3.frac (309904943248) 1099511627776 := root129_rup_cert (309904943248 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082F00.g.lo = N3.frac (309904943245) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (309904943245 : Int) * 1099511627776 = (309904943245 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F00AtanValue.lo))) = q11EdgeS000G032082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082F00.g.hi = N3.frac (19369058953) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (309904943248 : Int) * 68719476736 = (19369058953 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F00AtanValue.hi))) = q11EdgeS000G032082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082F00.l.lo = N3.frac (1172696743145) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1172696743145 : Int) * 1099511627776 = (1172696743145 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.lo) = q11EdgeS000G032082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082F00.l.hi = N3.frac (2345393486291) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2345393486291 : Int) * 2199023255552 = (2345393486291 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F00LogValue.hi) = q11EdgeS000G032082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082F00.a.lo = N3.frac (213189218165) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (213189218165 : Int) * 137438953472 = (213189218165 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G032082F00AtanValue.lo = q11EdgeS000G032082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082F00.a.hi = N3.frac (852756872661) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852756872661 : Int) * 549755813888 = (852756872661 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G032082F00AtanValue.hi = q11EdgeS000G032082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082F00_exact : edge (q11EdgeS000G032082X + frequencyEdge 0) q11EdgeS000G032082Y = q11EdgeS000G032082F00 := by
  rw [q11EdgeS000G032082F00U_exact]
  exact q11EdgeS000G032082F00AtU_exact

end Li2Lean.P0.Q11Data
end
