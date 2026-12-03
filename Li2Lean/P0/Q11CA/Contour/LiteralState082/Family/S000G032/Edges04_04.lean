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
def q11EdgeS000G032082P04U : Rat := ((15791324765366917 : Rat) / 9542671415102500)
def q11EdgeS000G032082P04LogArgument : Rat := ((249662419371463764533749263084889 : Rat) / 91062577736614349865085506250000)
def q11EdgeS000G032082P04AtanArgument : Rat := ((15791324765366917 : Rat) / 544501171875000)
theorem q11EdgeS000G032082P04U_exact : q11EdgeS000G032082X - pinnedEdge 4 = q11EdgeS000G032082P04U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 32 - (24 : Int) * 2385667853775625) * (9542671415102500 : Int) = (15791324765366917 : Int) * 2385667853775625 * 32 := rfl
  have hBridge7 : (q11EdgeS000G032082X - pinnedEdge 4) = N3.frac (15791324765366917) (9542671415102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082P04U = N3.frac (15791324765366917) (9542671415102500) := rfl
  have hInt9 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15791324765366917 : Int) * 9542671415102500 = (15791324765366917 : Int) * 9542671415102500 := rfl
  have hBridge12 : (q11EdgeS000G032082X - pinnedEdge 4) = q11EdgeS000G032082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082P04LogArgument_exact : q11EdgeS000G032082P04U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082P04LogArgument := by
  have hBridge1 : q11EdgeS000G032082P04U = N3.frac (15791324765366917) (9542671415102500) := rfl
  have hInt2 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15791324765366917 : Int) * (15791324765366917 : Int) * (91062577736614349865085506250000 : Int) = (249365937845290516242733638084889 : Int) * 9542671415102500 * 9542671415102500 := rfl
  have hBridge6 : (q11EdgeS000G032082P04U * q11EdgeS000G032082P04U) = N3.frac (249365937845290516242733638084889) (91062577736614349865085506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04U ^ 2) = (q11EdgeS000G032082P04U * q11EdgeS000G032082P04U) := pow_two q11EdgeS000G032082P04U
  have hBridge8 : (q11EdgeS000G032082P04U ^ 2) = N3.frac (249365937845290516242733638084889) (91062577736614349865085506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt10 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217800468750 : Int) * (217800468750 : Int) * (14570012437858295978413681 : Int) = (47437044187719726562500 : Int) * 3817068566041 * 3817068566041 := rfl
  have hBridge14 : (q11EdgeS000G032082Y * q11EdgeS000G032082Y) = N3.frac (47437044187719726562500) (14570012437858295978413681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G032082Y ^ 2) = (q11EdgeS000G032082Y * q11EdgeS000G032082Y) := pow_two q11EdgeS000G032082Y
  have hBridge16 : (q11EdgeS000G032082Y ^ 2) = N3.frac (47437044187719726562500) (14570012437858295978413681) := hBridge15.trans hBridge14
  have hInt17 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((249365937845290516242733638084889 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 91062577736614349865085506250000) * (91062577736614349865085506250000 : Int) = (249662419371463764533749263084889 : Int) * 91062577736614349865085506250000 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082P04U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (249662419371463764533749263084889) (91062577736614349865085506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082P04LogArgument = N3.frac (249662419371463764533749263084889) (91062577736614349865085506250000) := rfl
  have hInt23 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249662419371463764533749263084889 : Int) * 91062577736614349865085506250000 = (249662419371463764533749263084889 : Int) * 91062577736614349865085506250000 := rfl
  have hBridge26 : ((q11EdgeS000G032082P04U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082P04AtanArgument_exact : q11EdgeS000G032082P04U / q11EdgeS000G032082Y = q11EdgeS000G032082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G032082P04U = N3.frac (15791324765366917) (9542671415102500) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544501171875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15791324765366917 : Int) * 3817068566041 * (544501171875000 : Int) = (15791324765366917 : Int) * 9542671415102500 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082P04U / q11EdgeS000G032082Y) = N3.frac (15791324765366917) (544501171875000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082P04AtanArgument = N3.frac (15791324765366917) (544501171875000) := rfl
  have hInt10 : (544501171875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (544501171875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15791324765366917 : Int) * 544501171875000 = (15791324765366917 : Int) * 544501171875000 := rfl
  have hBridge13 : (q11EdgeS000G032082P04U / q11EdgeS000G032082Y) = q11EdgeS000G032082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082P04LogK : Int := 2
def q11EdgeS000G032082P04LogDown : Rat := ((376810567991 : Rat) / 549755813888)
def q11EdgeS000G032082P04LogUp : Rat := ((753621135983 : Rat) / 1099511627776)
def q11EdgeS000G032082P04LogY : Rat := ((-172945245897 : Rat) / 926566381879)
theorem q11EdgeS000G032082P04LogK_exact : logRed q11EdgeS000G032082P04LogArgument = q11EdgeS000G032082P04LogK := by
  have hBridge1 : q11EdgeS000G032082P04LogArgument = N3.frac (249662419371463764533749263084889) (91062577736614349865085506250000) := rfl
  have hInt2 : (91062577736614349865085506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-45365849416278613935052920875991 : Int) * 249662419371463764533749263084889 + (124377631334673055596537603736780 : Int) * 91062577736614349865085506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082P04LogArgument.num = (249662419371463764533749263084889 : Int) ∧ q11EdgeS000G032082P04LogArgument.den = (91062577736614349865085506250000 : Nat) := N3.canonical hInt2 (-45365849416278613935052920875991) (124377631334673055596537603736780) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 107 ≤ 249662419371463764533749263084889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (249662419371463764533749263084889 : Nat) < 2 ^ (107 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 249662419371463764533749263084889 = 107 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 106 ≤ 91062577736614349865085506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (91062577736614349865085506250000 : Nat) < 2 ^ (106 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 91062577736614349865085506250000 = 106 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (182125155473228699730171012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249662419371463764533749263084889 : Int) * 1 * (182125155473228699730171012500000 : Int) = (249662419371463764533749263084889 : Int) * 91062577736614349865085506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082P04LogArgument / pow2z (1 : Int)) = N3.frac (249662419371463764533749263084889) (182125155473228699730171012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (182125155473228699730171012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182125155473228699730171012499999 rfl
  have hInt41 : (4 : Int) * 182125155473228699730171012500000 < (249662419371463764533749263084889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20486636221476494680563739254666 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G032082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (107 : Int) - 106 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G032082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 249662419371463764533749263084889 : Int) - (Nat.log2 91062577736614349865085506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G032082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G032082P04LogDown_exact : rdn (q11EdgeS000G032082P04LogArgument / pow2z q11EdgeS000G032082P04LogK) = q11EdgeS000G032082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G032082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P04LogArgument = N3.frac (249662419371463764533749263084889) (91062577736614349865085506250000) := rfl
  have hInt10 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (249662419371463764533749263084889 : Int) * 1 * (364250310946457399460342025000000 : Int) = (249662419371463764533749263084889 : Int) * 91062577736614349865085506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P04LogArgument / pow2z q11EdgeS000G032082P04LogK) = N3.frac (249662419371463764533749263084889) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (364250310946457399460342025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753621135982 : Int) * 364250310946457399460342025000000 ≤ (249662419371463764533749263084889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346523586430919303952528108276864 rfl
  have hInt18 : (249662419371463764533749263084889 : Int) * 1099511627776 < ((753621135982 : Int)+1) * 364250310946457399460342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17726724515538095507813916723135 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082P04LogArgument / pow2z q11EdgeS000G032082P04LogK)) = N3.frac (753621135982) 1099511627776 := root129_rdn_cert (753621135982 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P04LogDown = N3.frac (376810567991) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753621135982 : Int) * 549755813888 = (376810567991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082P04LogArgument / pow2z q11EdgeS000G032082P04LogK)) = q11EdgeS000G032082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P04LogUp_exact : rup (q11EdgeS000G032082P04LogArgument / pow2z q11EdgeS000G032082P04LogK) = q11EdgeS000G032082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G032082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P04LogArgument = N3.frac (249662419371463764533749263084889) (91062577736614349865085506250000) := rfl
  have hInt10 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (249662419371463764533749263084889 : Int) * 1 * (364250310946457399460342025000000 : Int) = (249662419371463764533749263084889 : Int) * 91062577736614349865085506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P04LogArgument / pow2z q11EdgeS000G032082P04LogK) = N3.frac (249662419371463764533749263084889) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (364250310946457399460342025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753621135983 : Int)-1) * 364250310946457399460342025000000 < (249662419371463764533749263084889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346523586430919303952528108276863 rfl
  have hInt18 : (249662419371463764533749263084889 : Int) * 1099511627776 ≤ (753621135983 : Int) * 364250310946457399460342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17726724515538095507813916723136 rfl
  have hBridge19 : (rup (q11EdgeS000G032082P04LogArgument / pow2z q11EdgeS000G032082P04LogK)) = N3.frac (753621135983) 1099511627776 := root129_rup_cert (753621135983 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P04LogUp = N3.frac (753621135983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753621135983 : Int) * 1099511627776 = (753621135983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082P04LogArgument / pow2z q11EdgeS000G032082P04LogK)) = q11EdgeS000G032082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P04LogY_exact : logCoordinate q11EdgeS000G032082P04LogDown = q11EdgeS000G032082P04LogY := by
  have hBridge1 : q11EdgeS000G032082P04LogDown = N3.frac (376810567991) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376810567991 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-172945245897 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082P04LogDown - (1 : Rat)) = N3.frac (-172945245897) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376810567991 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926566381879 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082P04LogDown + (1 : Rat)) = N3.frac (926566381879) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-172945245897 : Int) * 549755813888 * (926566381879 : Int) = (-172945245897 : Int) * 549755813888 * (926566381879 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082P04LogDown - (1 : Rat)) / (q11EdgeS000G032082P04LogDown + (1 : Rat))) = N3.frac (-172945245897) (926566381879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082P04LogDown = ((q11EdgeS000G032082P04LogDown - (1 : Rat)) / (q11EdgeS000G032082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082P04LogDown = N3.frac (-172945245897) (926566381879) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt23 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-172945245897 : Int) * 926566381879 = (-172945245897 : Int) * 926566381879 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082P04LogDown = q11EdgeS000G032082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082P04LogH0 : Rat := ((181696838103074241899719110308897574515318125961913738348029234197807771721172133435272253519979840457833299106018970412492 : Rat) / 179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385)
def q11EdgeS000G032082P04LogH1 : Rat := ((213641221342350168176761582390487074105477765036558581472259741418318390357121754335917992538444769 : Rat) / 627471919641776442777084118693966130412750537787495573770292449441357937315331858286960564252965955)
def q11EdgeS000G032082P04LogH2 : Rat := ((49971092035797027409666504796590761896669497690515823088293852233999044192 : Rat) / 243623940127695604883917763367046654443814068297710654104438571474150617585)
def q11EdgeS000G032082P04LogH3 : Rat := ((8333678303079161159319470923419961658450518085015 : Rat) / 56754052902218232150114086878048255104648924617837)
def q11EdgeS000G032082P04LogH4 : Rat := ((9712968383017113613288532 : Rat) / 84994000742805745097493459)
def q11EdgeS000G032082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P04LogP1 : Rat := ((29910058078373795334609 : Rat) / 858525260028340859570641)
def q11EdgeS000G032082P04LogP2 : Rat := ((894611574251693534419020989795179454273182881 : Rat) / 737065622106730287663819310104522793566869150881)
def q11EdgeS000G032082P04LogP3 : Rat := ((26757884143453564637072505826157942611037928727110609127898845628529 : Rat) / 632789454877131441256929255498822479074841735838209491180359925906884721)
def q11EdgeS000G032082P04LogP4 : Rat := ((800329868785093374047796721707745762058618222231878873850752006447175562386082834471460161 : Rat) / 543265731291581335737735167700403576114935530551944219714538917265244967372581695486545943076161)
def q11EdgeS000G032082P04LogP5 : Rat := ((23937912857219421689522678936280184057981599948420410794988577903247851456606249952585307436529281168541808012049 : Rat) / 466407353221591619875462671354266660662860242075841007479187419121749693763588392496750274005628848590741568665222589201)
def q11EdgeS000G032082P04LogP6 : Rat := ((715984363834483704469501628054056168337240301502345630848611501026888693073487427122693752920663413876531782895532641432291693058703841 : Rat) / 400422494203697168367770239848910685640882366394341390829423832288014711922139503140555983110488650056410004344206683643310968348851747183247841)
theorem q11EdgeS000G032082P04LogH6_exact : hsum (q11EdgeS000G032082P04LogY ^ 2) 6 0 = q11EdgeS000G032082P04LogH6 := by
  have hBridge1 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt2 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge6 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge8 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082P04LogH5_exact : hsum (q11EdgeS000G032082P04LogY ^ 2) 5 1 = q11EdgeS000G032082P04LogH5 := by
  have hBridge1 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt2 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge6 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge8 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29910058078373795334609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 858525260028340859570641 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH6)) = q11EdgeS000G032082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P04LogY ^ 2) 5 0 q11EdgeS000G032082P04LogH6 q11EdgeS000G032082P04LogH5 q11EdgeS000G032082P04LogH6_exact hBridge32
theorem q11EdgeS000G032082P04LogH4_exact : hsum (q11EdgeS000G032082P04LogY ^ 2) 4 2 = q11EdgeS000G032082P04LogH4 := by
  have hBridge1 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt2 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge6 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge8 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P04LogH4 = N3.frac (9712968383017113613288532) (84994000742805745097493459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9443777860311749455277051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29910058078373795334609 : Int) * (1 : Int) * (9443777860311749455277051 : Int) = (29910058078373795334609 : Int) * 858525260028340859570641 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH5) = N3.frac (29910058078373795334609) (9443777860311749455277051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9443777860311749455277051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84994000742805745097493459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9443777860311749455277051 + (29910058078373795334609 : Int) * 9) * (84994000742805745097493459 : Int) = (9712968383017113613288532 : Int) * 9 * 9443777860311749455277051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH5)) = N3.frac (9712968383017113613288532) (84994000742805745097493459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84994000742805745097493459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84994000742805745097493459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9712968383017113613288532 : Int) * 84994000742805745097493459 = (9712968383017113613288532 : Int) * 84994000742805745097493459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH5)) = q11EdgeS000G032082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P04LogY ^ 2) 4 1 q11EdgeS000G032082P04LogH5 q11EdgeS000G032082P04LogH4 q11EdgeS000G032082P04LogH5_exact hBridge32
theorem q11EdgeS000G032082P04LogH3_exact : hsum (q11EdgeS000G032082P04LogY ^ 2) 3 3 = q11EdgeS000G032082P04LogH3 := by
  have hBridge1 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt2 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge6 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge8 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P04LogH3 = N3.frac (8333678303079161159319470923419961658450518085015) (56754052902218232150114086878048255104648924617837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P04LogH4 = N3.frac (9712968383017113613288532) (84994000742805745097493459) := rfl
  have hInt19 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84994000742805745097493459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8107721843174033164302012411149750729235560659691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29910058078373795334609 : Int) * (9712968383017113613288532 : Int) * (8107721843174033164302012411149750729235560659691 : Int) = (32279494272161142145351216038601561316422489332 : Int) * 858525260028340859570641 * 84994000742805745097493459 := rfl
  have hBridge23 : ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH4) = N3.frac (32279494272161142145351216038601561316422489332) (8107721843174033164302012411149750729235560659691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8107721843174033164302012411149750729235560659691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56754052902218232150114086878048255104648924617837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8107721843174033164302012411149750729235560659691 + (32279494272161142145351216038601561316422489332 : Int) * 7) * (56754052902218232150114086878048255104648924617837 : Int) = (8333678303079161159319470923419961658450518085015 : Int) * 7 * 8107721843174033164302012411149750729235560659691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH4)) = N3.frac (8333678303079161159319470923419961658450518085015) (56754052902218232150114086878048255104648924617837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56754052902218232150114086878048255104648924617837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56754052902218232150114086878048255104648924617837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8333678303079161159319470923419961658450518085015 : Int) * 56754052902218232150114086878048255104648924617837 = (8333678303079161159319470923419961658450518085015 : Int) * 56754052902218232150114086878048255104648924617837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH4)) = q11EdgeS000G032082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P04LogY ^ 2) 3 2 q11EdgeS000G032082P04LogH4 q11EdgeS000G032082P04LogH3 q11EdgeS000G032082P04LogH4_exact hBridge32
theorem q11EdgeS000G032082P04LogH2_exact : hsum (q11EdgeS000G032082P04LogY ^ 2) 2 4 = q11EdgeS000G032082P04LogH2 := by
  have hBridge1 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt2 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge6 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge8 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P04LogH2 = N3.frac (49971092035797027409666504796590761896669497690515823088293852233999044192) (243623940127695604883917763367046654443814068297710654104438571474150617585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P04LogH3 = N3.frac (8333678303079161159319470923419961658450518085015) (56754052902218232150114086878048255104648924617837) := rfl
  have hInt19 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56754052902218232150114086878048255104648924617837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48724788025539120976783552673409330888762813659542130820887714294830123517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29910058078373795334609 : Int) * (8333678303079161159319470923419961658450518085015 : Int) * (48724788025539120976783552673409330888762813659542130820887714294830123517 : Int) = (249260802051581286576590424636286201581336806194738453481227587833784135 : Int) * 858525260028340859570641 * 56754052902218232150114086878048255104648924617837 := rfl
  have hBridge23 : ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH3) = N3.frac (249260802051581286576590424636286201581336806194738453481227587833784135) (48724788025539120976783552673409330888762813659542130820887714294830123517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48724788025539120976783552673409330888762813659542130820887714294830123517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (243623940127695604883917763367046654443814068297710654104438571474150617585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48724788025539120976783552673409330888762813659542130820887714294830123517 + (249260802051581286576590424636286201581336806194738453481227587833784135 : Int) * 5) * (243623940127695604883917763367046654443814068297710654104438571474150617585 : Int) = (49971092035797027409666504796590761896669497690515823088293852233999044192 : Int) * 5 * 48724788025539120976783552673409330888762813659542130820887714294830123517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH3)) = N3.frac (49971092035797027409666504796590761896669497690515823088293852233999044192) (243623940127695604883917763367046654443814068297710654104438571474150617585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (243623940127695604883917763367046654443814068297710654104438571474150617585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (243623940127695604883917763367046654443814068297710654104438571474150617585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49971092035797027409666504796590761896669497690515823088293852233999044192 : Int) * 243623940127695604883917763367046654443814068297710654104438571474150617585 = (49971092035797027409666504796590761896669497690515823088293852233999044192 : Int) * 243623940127695604883917763367046654443814068297710654104438571474150617585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH3)) = q11EdgeS000G032082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P04LogY ^ 2) 2 3 q11EdgeS000G032082P04LogH3 q11EdgeS000G032082P04LogH2 q11EdgeS000G032082P04LogH3_exact hBridge32
theorem q11EdgeS000G032082P04LogH1_exact : hsum (q11EdgeS000G032082P04LogY ^ 2) 1 5 = q11EdgeS000G032082P04LogH1 := by
  have hBridge1 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt2 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge6 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge8 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P04LogH1 = N3.frac (213641221342350168176761582390487074105477765036558581472259741418318390357121754335917992538444769) (627471919641776442777084118693966130412750537787495573770292449441357937315331858286960564252965955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P04LogH2 = N3.frac (49971092035797027409666504796590761896669497690515823088293852233999044192) (243623940127695604883917763367046654443814068297710654104438571474150617585) := rfl
  have hInt19 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (243623940127695604883917763367046654443814068297710654104438571474150617585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209157306547258814259028039564655376804250179262498524590097483147119312438443952762320188084321985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29910058078373795334609 : Int) * (49971092035797027409666504796590761896669497690515823088293852233999044192 : Int) * (209157306547258814259028039564655376804250179262498524590097483147119312438443952762320188084321985 : Int) = (1494638265030451305911180941943899100409195258020018960720752757066359306225933857865934818040928 : Int) * 858525260028340859570641 * 243623940127695604883917763367046654443814068297710654104438571474150617585 := rfl
  have hBridge23 : ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH2) = N3.frac (1494638265030451305911180941943899100409195258020018960720752757066359306225933857865934818040928) (209157306547258814259028039564655376804250179262498524590097483147119312438443952762320188084321985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209157306547258814259028039564655376804250179262498524590097483147119312438443952762320188084321985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (627471919641776442777084118693966130412750537787495573770292449441357937315331858286960564252965955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 209157306547258814259028039564655376804250179262498524590097483147119312438443952762320188084321985 + (1494638265030451305911180941943899100409195258020018960720752757066359306225933857865934818040928 : Int) * 3) * (627471919641776442777084118693966130412750537787495573770292449441357937315331858286960564252965955 : Int) = (213641221342350168176761582390487074105477765036558581472259741418318390357121754335917992538444769 : Int) * 3 * 209157306547258814259028039564655376804250179262498524590097483147119312438443952762320188084321985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH2)) = N3.frac (213641221342350168176761582390487074105477765036558581472259741418318390357121754335917992538444769) (627471919641776442777084118693966130412750537787495573770292449441357937315331858286960564252965955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (627471919641776442777084118693966130412750537787495573770292449441357937315331858286960564252965955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (627471919641776442777084118693966130412750537787495573770292449441357937315331858286960564252965955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213641221342350168176761582390487074105477765036558581472259741418318390357121754335917992538444769 : Int) * 627471919641776442777084118693966130412750537787495573770292449441357937315331858286960564252965955 = (213641221342350168176761582390487074105477765036558581472259741418318390357121754335917992538444769 : Int) * 627471919641776442777084118693966130412750537787495573770292449441357937315331858286960564252965955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH2)) = q11EdgeS000G032082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P04LogY ^ 2) 1 4 q11EdgeS000G032082P04LogH2 q11EdgeS000G032082P04LogH1 q11EdgeS000G032082P04LogH2_exact hBridge32
theorem q11EdgeS000G032082P04LogH0_exact : hsum (q11EdgeS000G032082P04LogY ^ 2) 0 6 = q11EdgeS000G032082P04LogH0 := by
  have hBridge1 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt2 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge6 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge8 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P04LogH0 = N3.frac (181696838103074241899719110308897574515318125961913738348029234197807771721172133435272253519979840457833299106018970412492) (179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P04LogH1 = N3.frac (213641221342350168176761582390487074105477765036558581472259741418318390357121754335917992538444769) (627471919641776442777084118693966130412750537787495573770292449441357937315331858286960564252965955) := rfl
  have hInt19 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (627471919641776442777084118693966130412750537787495573770292449441357937315331858286960564252965955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29910058078373795334609 : Int) * (213641221342350168176761582390487074105477765036558581472259741418318390357121754335917992538444769 : Int) * (179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385 : Int) = (2130007112761468247665981837504910160116932762714950468542077835934139622190602324023398027812733750397795169908273570107 : Int) * 858525260028340859570641 * 627471919641776442777084118693966130412750537787495573770292449441357937315331858286960564252965955 := rfl
  have hBridge23 : ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH1) = N3.frac (2130007112761468247665981837504910160116932762714950468542077835934139622190602324023398027812733750397795169908273570107) (179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385 + (2130007112761468247665981837504910160116932762714950468542077835934139622190602324023398027812733750397795169908273570107 : Int) * 1) * (179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385 : Int) = (181696838103074241899719110308897574515318125961913738348029234197807771721172133435272253519979840457833299106018970412492 : Int) * 1 * 179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH1)) = N3.frac (181696838103074241899719110308897574515318125961913738348029234197807771721172133435272253519979840457833299106018970412492) (179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181696838103074241899719110308897574515318125961913738348029234197807771721172133435272253519979840457833299106018970412492 : Int) * 179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385 = (181696838103074241899719110308897574515318125961913738348029234197807771721172133435272253519979840457833299106018970412492 : Int) * 179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P04LogY ^ 2) * q11EdgeS000G032082P04LogH1)) = q11EdgeS000G032082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P04LogY ^ 2) 0 5 q11EdgeS000G032082P04LogH1 q11EdgeS000G032082P04LogH0 q11EdgeS000G032082P04LogH1_exact hBridge32
theorem q11EdgeS000G032082P04LogP0_exact : (q11EdgeS000G032082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P04LogP0 := by
  have hBridge1 : q11EdgeS000G032082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082P04LogP1_exact : (q11EdgeS000G032082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P04LogP1 := by
  have hBridge1 : q11EdgeS000G032082P04LogP1 = N3.frac (29910058078373795334609) (858525260028340859570641) := rfl
  have hBridge2 : q11EdgeS000G032082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt4 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge8 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge10 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29910058078373795334609 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 1 * 858525260028340859570641 := rfl
  have hBridge15 : (q11EdgeS000G032082P04LogP0 * (q11EdgeS000G032082P04LogY ^ 2)) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29910058078373795334609 : Int) * 858525260028340859570641 = (29910058078373795334609 : Int) * 858525260028340859570641 := rfl
  have hBridge19 : (q11EdgeS000G032082P04LogP0 * (q11EdgeS000G032082P04LogY ^ 2)) = q11EdgeS000G032082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P04LogY ^ 2) 0 q11EdgeS000G032082P04LogP0 q11EdgeS000G032082P04LogP1 q11EdgeS000G032082P04LogP0_exact hBridge19
theorem q11EdgeS000G032082P04LogP2_exact : (q11EdgeS000G032082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P04LogP2 := by
  have hBridge1 : q11EdgeS000G032082P04LogP2 = N3.frac (894611574251693534419020989795179454273182881) (737065622106730287663819310104522793566869150881) := rfl
  have hBridge2 : q11EdgeS000G032082P04LogP1 = N3.frac (29910058078373795334609) (858525260028340859570641) := rfl
  have hBridge3 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt4 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge8 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge10 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge9.trans hBridge8
  have hInt11 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (737065622106730287663819310104522793566869150881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29910058078373795334609 : Int) * (29910058078373795334609 : Int) * (737065622106730287663819310104522793566869150881 : Int) = (894611574251693534419020989795179454273182881 : Int) * 858525260028340859570641 * 858525260028340859570641 := rfl
  have hBridge15 : (q11EdgeS000G032082P04LogP1 * (q11EdgeS000G032082P04LogY ^ 2)) = N3.frac (894611574251693534419020989795179454273182881) (737065622106730287663819310104522793566869150881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737065622106730287663819310104522793566869150881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (737065622106730287663819310104522793566869150881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (894611574251693534419020989795179454273182881 : Int) * 737065622106730287663819310104522793566869150881 = (894611574251693534419020989795179454273182881 : Int) * 737065622106730287663819310104522793566869150881 := rfl
  have hBridge19 : (q11EdgeS000G032082P04LogP1 * (q11EdgeS000G032082P04LogY ^ 2)) = q11EdgeS000G032082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P04LogY ^ 2) 1 q11EdgeS000G032082P04LogP1 q11EdgeS000G032082P04LogP2 q11EdgeS000G032082P04LogP1_exact hBridge19
theorem q11EdgeS000G032082P04LogP3_exact : (q11EdgeS000G032082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P04LogP3 := by
  have hBridge1 : q11EdgeS000G032082P04LogP3 = N3.frac (26757884143453564637072505826157942611037928727110609127898845628529) (632789454877131441256929255498822479074841735838209491180359925906884721) := rfl
  have hBridge2 : q11EdgeS000G032082P04LogP2 = N3.frac (894611574251693534419020989795179454273182881) (737065622106730287663819310104522793566869150881) := rfl
  have hBridge3 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt4 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge8 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge10 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge9.trans hBridge8
  have hInt11 : (737065622106730287663819310104522793566869150881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (632789454877131441256929255498822479074841735838209491180359925906884721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (894611574251693534419020989795179454273182881 : Int) * (29910058078373795334609 : Int) * (632789454877131441256929255498822479074841735838209491180359925906884721 : Int) = (26757884143453564637072505826157942611037928727110609127898845628529 : Int) * 737065622106730287663819310104522793566869150881 * 858525260028340859570641 := rfl
  have hBridge15 : (q11EdgeS000G032082P04LogP2 * (q11EdgeS000G032082P04LogY ^ 2)) = N3.frac (26757884143453564637072505826157942611037928727110609127898845628529) (632789454877131441256929255498822479074841735838209491180359925906884721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (632789454877131441256929255498822479074841735838209491180359925906884721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (632789454877131441256929255498822479074841735838209491180359925906884721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26757884143453564637072505826157942611037928727110609127898845628529 : Int) * 632789454877131441256929255498822479074841735838209491180359925906884721 = (26757884143453564637072505826157942611037928727110609127898845628529 : Int) * 632789454877131441256929255498822479074841735838209491180359925906884721 := rfl
  have hBridge19 : (q11EdgeS000G032082P04LogP2 * (q11EdgeS000G032082P04LogY ^ 2)) = q11EdgeS000G032082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P04LogY ^ 2) 2 q11EdgeS000G032082P04LogP2 q11EdgeS000G032082P04LogP3 q11EdgeS000G032082P04LogP2_exact hBridge19
theorem q11EdgeS000G032082P04LogP4_exact : (q11EdgeS000G032082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P04LogP4 := by
  have hBridge1 : q11EdgeS000G032082P04LogP4 = N3.frac (800329868785093374047796721707745762058618222231878873850752006447175562386082834471460161) (543265731291581335737735167700403576114935530551944219714538917265244967372581695486545943076161) := rfl
  have hBridge2 : q11EdgeS000G032082P04LogP3 = N3.frac (26757884143453564637072505826157942611037928727110609127898845628529) (632789454877131441256929255498822479074841735838209491180359925906884721) := rfl
  have hBridge3 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt4 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge8 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge10 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge9.trans hBridge8
  have hInt11 : (632789454877131441256929255498822479074841735838209491180359925906884721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (543265731291581335737735167700403576114935530551944219714538917265244967372581695486545943076161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26757884143453564637072505826157942611037928727110609127898845628529 : Int) * (29910058078373795334609 : Int) * (543265731291581335737735167700403576114935530551944219714538917265244967372581695486545943076161 : Int) = (800329868785093374047796721707745762058618222231878873850752006447175562386082834471460161 : Int) * 632789454877131441256929255498822479074841735838209491180359925906884721 * 858525260028340859570641 := rfl
  have hBridge15 : (q11EdgeS000G032082P04LogP3 * (q11EdgeS000G032082P04LogY ^ 2)) = N3.frac (800329868785093374047796721707745762058618222231878873850752006447175562386082834471460161) (543265731291581335737735167700403576114935530551944219714538917265244967372581695486545943076161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (543265731291581335737735167700403576114935530551944219714538917265244967372581695486545943076161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (543265731291581335737735167700403576114935530551944219714538917265244967372581695486545943076161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (800329868785093374047796721707745762058618222231878873850752006447175562386082834471460161 : Int) * 543265731291581335737735167700403576114935530551944219714538917265244967372581695486545943076161 = (800329868785093374047796721707745762058618222231878873850752006447175562386082834471460161 : Int) * 543265731291581335737735167700403576114935530551944219714538917265244967372581695486545943076161 := rfl
  have hBridge19 : (q11EdgeS000G032082P04LogP3 * (q11EdgeS000G032082P04LogY ^ 2)) = q11EdgeS000G032082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P04LogY ^ 2) 3 q11EdgeS000G032082P04LogP3 q11EdgeS000G032082P04LogP4 q11EdgeS000G032082P04LogP3_exact hBridge19
theorem q11EdgeS000G032082P04LogP5_exact : (q11EdgeS000G032082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P04LogP5 := by
  have hBridge1 : q11EdgeS000G032082P04LogP5 = N3.frac (23937912857219421689522678936280184057981599948420410794988577903247851456606249952585307436529281168541808012049) (466407353221591619875462671354266660662860242075841007479187419121749693763588392496750274005628848590741568665222589201) := rfl
  have hBridge2 : q11EdgeS000G032082P04LogP4 = N3.frac (800329868785093374047796721707745762058618222231878873850752006447175562386082834471460161) (543265731291581335737735167700403576114935530551944219714538917265244967372581695486545943076161) := rfl
  have hBridge3 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt4 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge8 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge10 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge9.trans hBridge8
  have hInt11 : (543265731291581335737735167700403576114935530551944219714538917265244967372581695486545943076161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (466407353221591619875462671354266660662860242075841007479187419121749693763588392496750274005628848590741568665222589201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800329868785093374047796721707745762058618222231878873850752006447175562386082834471460161 : Int) * (29910058078373795334609 : Int) * (466407353221591619875462671354266660662860242075841007479187419121749693763588392496750274005628848590741568665222589201 : Int) = (23937912857219421689522678936280184057981599948420410794988577903247851456606249952585307436529281168541808012049 : Int) * 543265731291581335737735167700403576114935530551944219714538917265244967372581695486545943076161 * 858525260028340859570641 := rfl
  have hBridge15 : (q11EdgeS000G032082P04LogP4 * (q11EdgeS000G032082P04LogY ^ 2)) = N3.frac (23937912857219421689522678936280184057981599948420410794988577903247851456606249952585307436529281168541808012049) (466407353221591619875462671354266660662860242075841007479187419121749693763588392496750274005628848590741568665222589201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (466407353221591619875462671354266660662860242075841007479187419121749693763588392496750274005628848590741568665222589201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (466407353221591619875462671354266660662860242075841007479187419121749693763588392496750274005628848590741568665222589201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23937912857219421689522678936280184057981599948420410794988577903247851456606249952585307436529281168541808012049 : Int) * 466407353221591619875462671354266660662860242075841007479187419121749693763588392496750274005628848590741568665222589201 = (23937912857219421689522678936280184057981599948420410794988577903247851456606249952585307436529281168541808012049 : Int) * 466407353221591619875462671354266660662860242075841007479187419121749693763588392496750274005628848590741568665222589201 := rfl
  have hBridge19 : (q11EdgeS000G032082P04LogP4 * (q11EdgeS000G032082P04LogY ^ 2)) = q11EdgeS000G032082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P04LogY ^ 2) 4 q11EdgeS000G032082P04LogP4 q11EdgeS000G032082P04LogP5 q11EdgeS000G032082P04LogP4_exact hBridge19
theorem q11EdgeS000G032082P04LogP6_exact : (q11EdgeS000G032082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P04LogP6 := by
  have hBridge1 : q11EdgeS000G032082P04LogP6 = N3.frac (715984363834483704469501628054056168337240301502345630848611501026888693073487427122693752920663413876531782895532641432291693058703841) (400422494203697168367770239848910685640882366394341390829423832288014711922139503140555983110488650056410004344206683643310968348851747183247841) := rfl
  have hBridge2 : q11EdgeS000G032082P04LogP5 = N3.frac (23937912857219421689522678936280184057981599948420410794988577903247851456606249952585307436529281168541808012049) (466407353221591619875462671354266660662860242075841007479187419121749693763588392496750274005628848590741568665222589201) := rfl
  have hBridge3 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hInt4 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge8 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge10 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge9.trans hBridge8
  have hInt11 : (466407353221591619875462671354266660662860242075841007479187419121749693763588392496750274005628848590741568665222589201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (400422494203697168367770239848910685640882366394341390829423832288014711922139503140555983110488650056410004344206683643310968348851747183247841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23937912857219421689522678936280184057981599948420410794988577903247851456606249952585307436529281168541808012049 : Int) * (29910058078373795334609 : Int) * (400422494203697168367770239848910685640882366394341390829423832288014711922139503140555983110488650056410004344206683643310968348851747183247841 : Int) = (715984363834483704469501628054056168337240301502345630848611501026888693073487427122693752920663413876531782895532641432291693058703841 : Int) * 466407353221591619875462671354266660662860242075841007479187419121749693763588392496750274005628848590741568665222589201 * 858525260028340859570641 := rfl
  have hBridge15 : (q11EdgeS000G032082P04LogP5 * (q11EdgeS000G032082P04LogY ^ 2)) = N3.frac (715984363834483704469501628054056168337240301502345630848611501026888693073487427122693752920663413876531782895532641432291693058703841) (400422494203697168367770239848910685640882366394341390829423832288014711922139503140555983110488650056410004344206683643310968348851747183247841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (400422494203697168367770239848910685640882366394341390829423832288014711922139503140555983110488650056410004344206683643310968348851747183247841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (400422494203697168367770239848910685640882366394341390829423832288014711922139503140555983110488650056410004344206683643310968348851747183247841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (715984363834483704469501628054056168337240301502345630848611501026888693073487427122693752920663413876531782895532641432291693058703841 : Int) * 400422494203697168367770239848910685640882366394341390829423832288014711922139503140555983110488650056410004344206683643310968348851747183247841 = (715984363834483704469501628054056168337240301502345630848611501026888693073487427122693752920663413876531782895532641432291693058703841 : Int) * 400422494203697168367770239848910685640882366394341390829423832288014711922139503140555983110488650056410004344206683643310968348851747183247841 := rfl
  have hBridge19 : (q11EdgeS000G032082P04LogP5 * (q11EdgeS000G032082P04LogY ^ 2)) = q11EdgeS000G032082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P04LogY ^ 2) 5 q11EdgeS000G032082P04LogP5 q11EdgeS000G032082P04LogP6 q11EdgeS000G032082P04LogP5_exact hBridge19
def q11EdgeS000G032082P04LogPositive : QI := ⟨((1108926465011 : Rat) / 1099511627776), ((554463233267 : Rat) / 549755813888)⟩
theorem q11EdgeS000G032082P04LogPositive_exact : logPos q11EdgeS000G032082P04LogArgument q11EdgeS000G032082P04LogK = q11EdgeS000G032082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082P04LogArgument q11EdgeS000G032082P04LogK q11EdgeS000G032082P04LogDown q11EdgeS000G032082P04LogUp q11EdgeS000G032082P04LogY q11EdgeS000G032082P04LogH0 q11EdgeS000G032082P04LogP6 q11EdgeS000G032082P04LogPositive
    q11EdgeS000G032082P04LogDown_exact q11EdgeS000G032082P04LogUp_exact q11EdgeS000G032082P04LogY_exact q11EdgeS000G032082P04LogH0_exact q11EdgeS000G032082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P04LogDown = N3.frac (376810567991) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082P04LogUp = N3.frac (753621135983) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082P04LogY = N3.frac (-172945245897) (926566381879) := rfl
  have hBridge7 : q11EdgeS000G032082P04LogH0 = N3.frac (181696838103074241899719110308897574515318125961913738348029234197807771721172133435272253519979840457833299106018970412492) (179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385) := rfl
  have hBridge8 : q11EdgeS000G032082P04LogP6 = N3.frac (715984363834483704469501628054056168337240301502345630848611501026888693073487427122693752920663413876531782895532641432291693058703841) (400422494203697168367770239848910685640882366394341390829423832288014711922139503140555983110488650056410004344206683643310968348851747183247841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376810567991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376810567990 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926566381879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926566381878 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-172945245897 : Int) * 1 < (0 : Int) * 926566381879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172945245896 rfl
  have hBridge16 : q11EdgeS000G032082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G032082P04LogY) = N3.frac (172945245897) (926566381879) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-172945245897) (926566381879))
  have hInt18 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-172945245897 : Int) * (181696838103074241899719110308897574515318125961913738348029234197807771721172133435272253519979840457833299106018970412492 : Int) * (166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415 : Int) = (-31423604344443573796993781947602358651538573887664391135302434473684466618655757538027255218154237310462808973725201110735196460545324 : Int) * 926566381879 * 179566830990312773652053128471392664355201193199198787879487156361873632098981531111248855492167106707435503936110696842385 := rfl
  have hBridge22 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogH0) = N3.frac (-31423604344443573796993781947602358651538573887664391135302434473684466618655757538027255218154237310462808973725201110735196460545324) (166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31423604344443573796993781947602358651538573887664391135302434473684466618655757538027255218154237310462808973725201110735196460545324 : Int) * (166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415 : Int) = (-62847208688887147593987563895204717303077147775328782270604868947368933237311515076054510436308474620925617947450402221470392921090648 : Int) * 1 * 166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogH0)) = N3.frac (-62847208688887147593987563895204717303077147775328782270604868947368933237311515076054510436308474620925617947450402221470392921090648) (166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (400422494203697168367770239848910685640882366394341390829423832288014711922139503140555983110488650056410004344206683643310968348851747183247841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371018021677284534519522359171577201613693532555056521439951911137320289881619284981643714859131300778462786976990258997952213723071450071749581635508273239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172945245897 : Int) * (715984363834483704469501628054056168337240301502345630848611501026888693073487427122693752920663413876531782895532641432291693058703841 : Int) * (371018021677284534519522359171577201613693532555056521439951911137320289881619284981643714859131300778462786976990258997952213723071450071749581635508273239 : Int) = (123826091861761898077517437000850577641333649565701583649396704826117533032443243775072138287889896045248271190403711335297617132267983837843390377 : Int) * 926566381879 * 400422494203697168367770239848910685640882366394341390829423832288014711922139503140555983110488650056410004344206683643310968348851747183247841 := rfl
  have hBridge32 : ((-q11EdgeS000G032082P04LogY) * q11EdgeS000G032082P04LogP6) = N3.frac (123826091861761898077517437000850577641333649565701583649396704826117533032443243775072138287889896045248271190403711335297617132267983837843390377) (371018021677284534519522359171577201613693532555056521439951911137320289881619284981643714859131300778462786976990258997952213723071450071749581635508273239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926566381879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-172945245897 : Int) * (-172945245897 : Int) * (858525260028340859570641 : Int) = (29910058078373795334609 : Int) * 926566381879 * 926566381879 := rfl
  have hBridge37 : (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) = N3.frac (29910058078373795334609) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G032082P04LogY ^ 2) = (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogY) := pow_two q11EdgeS000G032082P04LogY
  have hBridge39 : (q11EdgeS000G032082P04LogY ^ 2) = N3.frac (29910058078373795334609) (858525260028340859570641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 858525260028340859570641 - (29910058078373795334609 : Int) * 1) * (858525260028340859570641 : Int) = (828615201949967064236032 : Int) * 1 * 858525260028340859570641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G032082P04LogY ^ 2)) = N3.frac (828615201949967064236032) (858525260028340859570641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (371018021677284534519522359171577201613693532555056521439951911137320289881619284981643714859131300778462786976990258997952213723071450071749581635508273239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (858525260028340859570641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (358092169529236382219600236471914629691902915303954073851466944767962205926189594819560609799111154853856425723794957545127678744158897764267165864823881728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (828615201949967064236032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (123826091861761898077517437000850577641333649565701583649396704826117533032443243775072138287889896045248271190403711335297617132267983837843390377 : Int) * 858525260028340859570641 * (358092169529236382219600236471914629691902915303954073851466944767962205926189594819560609799111154853856425723794957545127678744158897764267165864823881728 : Int) = (123826091861761898077517437000850577641333649565701583649396704826117533032443243775072138287889896045248271190403711335297617132267983837843390377 : Int) * 371018021677284534519522359171577201613693532555056521439951911137320289881619284981643714859131300778462786976990258997952213723071450071749581635508273239 * (828615201949967064236032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G032082P04LogY) * q11EdgeS000G032082P04LogP6) / ((1 : Rat) - (q11EdgeS000G032082P04LogY ^ 2))) = N3.frac (123826091861761898077517437000850577641333649565701583649396704826117533032443243775072138287889896045248271190403711335297617132267983837843390377) (358092169529236382219600236471914629691902915303954073851466944767962205926189594819560609799111154853856425723794957545127678744158897764267165864823881728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (358092169529236382219600236471914629691902915303954073851466944767962205926189594819560609799111154853856425723794957545127678744158897764267165864823881728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (179046084764618191109800118235957314845951457651977036925733472383981102963094797409780304899555577426928212861897478772563839372079448882133582932411940864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (123826091861761898077517437000850577641333649565701583649396704826117533032443243775072138287889896045248271190403711335297617132267983837843390377 : Int) * (179046084764618191109800118235957314845951457651977036925733472383981102963094797409780304899555577426928212861897478772563839372079448882133582932411940864 : Int) = (123826091861761898077517437000850577641333649565701583649396704826117533032443243775072138287889896045248271190403711335297617132267983837843390377 : Int) * 1 * 358092169529236382219600236471914629691902915303954073851466944767962205926189594819560609799111154853856425723794957545127678744158897764267165864823881728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G032082P04LogY) * q11EdgeS000G032082P04LogP6) / ((1 : Rat) - (q11EdgeS000G032082P04LogY ^ 2)))) = N3.frac (123826091861761898077517437000850577641333649565701583649396704826117533032443243775072138287889896045248271190403711335297617132267983837843390377) (179046084764618191109800118235957314845951457651977036925733472383981102963094797409780304899555577426928212861897478772563839372079448882133582932411940864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G032082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G032082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G032082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G032082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753621135983 : Int) * 549755813888 - (376810567991 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G032082P04LogUp - q11EdgeS000G032082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753621135982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376810567991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (753621135982 : Int) = (1 : Int) * 1099511627776 * (376810567991 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G032082P04LogUp - q11EdgeS000G032082P04LogDown) / q11EdgeS000G032082P04LogDown) = N3.frac (1) (753621135982) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (179046084764618191109800118235957314845951457651977036925733472383981102963094797409780304899555577426928212861897478772563839372079448882133582932411940864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62847208688887147593987563895204717303077147775328782270604868947368933237311515076054510436308474620925617947450402221470392921090648 : Int) * 179046084764618191109800118235957314845951457651977036925733472383981102963094797409780304899555577426928212861897478772563839372079448882133582932411940864 - (123826091861761898077517437000850577641333649565701583649396704826117533032443243775072138287889896045248271190403711335297617132267983837843390377 : Int) * 166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415) * (6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240 : Int) = (-2367097846140001788048940843484739436447113416493401272724355888929381533937873029953952519954738290330250841712680700751676100607254085768161904341261382683 : Int) * 166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415 * 179046084764618191109800118235957314845951457651977036925733472383981102963094797409780304899555577426928212861897478772563839372079448882133582932411940864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P04LogY) * q11EdgeS000G032082P04LogP6) / ((1 : Rat) - (q11EdgeS000G032082P04LogY ^ 2))))) = N3.frac (-2367097846140001788048940843484739436447113416493401272724355888929381533937873029953952519954738290330250841712680700751676100607254085768161904341261382683) (6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G032082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (597630783725894612201977170778132059059934713155669812431399491638120518084365645345908229015774270052193398491517234519933164407995291793315449012224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2367097846140001788048940843484739436447113416493401272724355888929381533937873029953952519954738290330250841712680700751676100607254085768161904341261382683 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240) * (597630783725894612201977170778132059059934713155669812431399491638120518084365645345908229015774270052193398491517234519933164407995291793315449012224000000000000000000000 : Int) = (602748143482441300525956030204654530375277032380587044934510966788409369428042584053121347810604700066588674391885404547342258683807006241331792145965576740905938736329941 : Int) * 6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P04LogY) * q11EdgeS000G032082P04LogP6) / ((1 : Rat) - (q11EdgeS000G032082P04LogY ^ 2))))) + ((q11EdgeS000G032082P04LogK : Rat) * L2.lo)) = N3.frac (602748143482441300525956030204654530375277032380587044934510966788409369428042584053121347810604700066588674391885404547342258683807006241331792145965576740905938736329941) (597630783725894612201977170778132059059934713155669812431399491638120518084365645345908229015774270052193398491517234519933164407995291793315449012224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (179046084764618191109800118235957314845951457651977036925733472383981102963094797409780304899555577426928212861897478772563839372079448882133582932411940864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62847208688887147593987563895204717303077147775328782270604868947368933237311515076054510436308474620925617947450402221470392921090648 : Int) * 179046084764618191109800118235957314845951457651977036925733472383981102963094797409780304899555577426928212861897478772563839372079448882133582932411940864 + (123826091861761898077517437000850577641333649565701583649396704826117533032443243775072138287889896045248271190403711335297617132267983837843390377 : Int) * 166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415) * (6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240 : Int) = (-2367097837472175357725607978058518846387572981600045803125245033471612196109645717682925455699688610177958118545301717423416307136420886509403035692224056293 : Int) * 166380588896171997181339948507621062967900620077685281807178813152271588115365673682593526270556993886764227468829151548478099383141415 * 179046084764618191109800118235957314845951457651977036925733472383981102963094797409780304899555577426928212861897478772563839372079448882133582932411940864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P04LogY) * q11EdgeS000G032082P04LogP6) / ((1 : Rat) - (q11EdgeS000G032082P04LogY ^ 2))))) = N3.frac (-2367097837472175357725607978058518846387572981600045803125245033471612196109645717682925455699688610177958118545301717423416307136420886509403035692224056293) (6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753621135982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2367097837472175357725607978058518846387572981600045803125245033471612196109645717682925455699688610177958118545301717423416307136420886509403035692224056293 : Int) * 753621135982 + (1 : Int) * 6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240) * (6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240 : Int) = (-2367097837463860021719809816982331393176826142650717630197107965663700902663675086246527168065678462340362666775728198479517240194606879871755557569539967973 : Int) * 6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240 * 753621135982 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P04LogY) * q11EdgeS000G032082P04LogP6) / ((1 : Rat) - (q11EdgeS000G032082P04LogY ^ 2))))) + ((q11EdgeS000G032082P04LogUp - q11EdgeS000G032082P04LogDown) / q11EdgeS000G032082P04LogDown)) = N3.frac (-2367097837463860021719809816982331393176826142650717630197107965663700902663675086246527168065678462340362666775728198479517240194606879871755557569539967973) (6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G032082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (597630783725894612201977170778132059059934713155669812431399491638120518084365645345908229015774270052193398491517234519933164407995291793315449012224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2367097837463860021719809816982331393176826142650717630197107965663700902663675086246527168065678462340362666775728198479517240194606879871755557569539967973 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240) * (597630783725894612201977170778132059059934713155669812431399491638120518084365645345908229015774270052193398491517234519933164407995291793315449012224000000000000000000000 : Int) = (602748144309862657331916137286633453853210275380541330991646026650672002166060551923290417968273430211906972376954812267149295590333574597892100175881097993704910942948139 : Int) * 6266612966761636688843004138258506019608301017819196292400671533439338603708317909342310671484445209942487450166411757039734378022780710874675402634417930240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P04LogY) * q11EdgeS000G032082P04LogP6) / ((1 : Rat) - (q11EdgeS000G032082P04LogY ^ 2))))) + ((q11EdgeS000G032082P04LogUp - q11EdgeS000G032082P04LogDown) / q11EdgeS000G032082P04LogDown)) + ((q11EdgeS000G032082P04LogK : Rat) * L2.hi)) = N3.frac (602748144309862657331916137286633453853210275380541330991646026650672002166060551923290417968273430211906972376954812267149295590333574597892100175881097993704910942948139) (597630783725894612201977170778132059059934713155669812431399491638120518084365645345908229015774270052193398491517234519933164407995291793315449012224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (597630783725894612201977170778132059059934713155669812431399491638120518084365645345908229015774270052193398491517234519933164407995291793315449012224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108926465011 : Int) * 597630783725894612201977170778132059059934713155669812431399491638120518084365645345908229015774270052193398491517234519933164407995291793315449012224000000000000000000000 ≤ (602748143482441300525956030204654530375277032380587044934510966788409369428042584053121347810604700066588674391885404547342258683807006241331792145965576740905938736329941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431259722995068973005692669589608779560720466924547210244020978393339133883016069215046478983461115959301333332413677083811251547350559770131426361669704887465897116041216 rfl
  have hInt115 : (602748143482441300525956030204654530375277032380587044934510966788409369428042584053121347810604700066588674391885404547342258683807006241331792145965576740905938736329941 : Int) * 1099511627776 < ((1108926465011 : Int)+1) * 597630783725894612201977170778132059059934713155669812431399491638120518084365645345908229015774270052193398491517234519933164407995291793315449012224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166371060730825639196284501188523279499214246231122602187378513244781384201349576130861750032313154092892065159103557436121912860644732023184022650554295112534102883958783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P04LogY) * q11EdgeS000G032082P04LogP6) / ((1 : Rat) - (q11EdgeS000G032082P04LogY ^ 2))))) + ((q11EdgeS000G032082P04LogK : Rat) * L2.lo))) = N3.frac (1108926465011) 1099511627776 := root129_rdn_cert (1108926465011 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (597630783725894612201977170778132059059934713155669812431399491638120518084365645345908229015774270052193398491517234519933164407995291793315449012224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108926466534 : Int)-1) * 597630783725894612201977170778132059059934713155669812431399491638120518084365645345908229015774270052193398491517234519933164407995291793315449012224000000000000000000000 < (602748144309862657331916137286633453853210275380541330991646026650672002166060551923290417968273430211906972376954812267149295590333574597892100175881097993704910942948139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596609770531162717822350373819138117482381600263603297889584381371314222343766014129412368428824939722434255588438403459869754491473900628396506189262431886023380239908863 rfl
  have hInt119 : (602748144309862657331916137286633453853210275380541330991646026650672002166060551923290417968273430211906972376954812267149295590333574597892100175881097993704910942948139 : Int) * 1099511627776 ≤ (1108926466534 : Int) * 597630783725894612201977170778132059059934713155669812431399491638120518084365645345908229015774270052193398491517234519933164407995291793315449012224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1021013194731894379626796958993941577553112892066514541815110266806295740599631216495860586949330329759142903078831060063409916521391164918942822961568113976619760091136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P04LogY) * q11EdgeS000G032082P04LogP6) / ((1 : Rat) - (q11EdgeS000G032082P04LogY ^ 2))))) + ((q11EdgeS000G032082P04LogUp - q11EdgeS000G032082P04LogDown) / q11EdgeS000G032082P04LogDown)) + ((q11EdgeS000G032082P04LogK : Rat) * L2.hi))) = N3.frac (1108926466534) 1099511627776 := root129_rup_cert (1108926466534 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G032082P04LogPositive.lo = N3.frac (1108926465011) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G032082P04LogPositive.hi = N3.frac (554463233267) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108926465011 : Int) * 1099511627776 = (1108926465011 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P04LogY) * q11EdgeS000G032082P04LogP6) / ((1 : Rat) - (q11EdgeS000G032082P04LogY ^ 2))))) + ((q11EdgeS000G032082P04LogK : Rat) * L2.lo))) = q11EdgeS000G032082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108926466534 : Int) * 549755813888 = (554463233267 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G032082P04LogY * q11EdgeS000G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P04LogY) * q11EdgeS000G032082P04LogP6) / ((1 : Rat) - (q11EdgeS000G032082P04LogY ^ 2))))) + ((q11EdgeS000G032082P04LogUp - q11EdgeS000G032082P04LogDown) / q11EdgeS000G032082P04LogDown)) + ((q11EdgeS000G032082P04LogK : Rat) * L2.hi))) = q11EdgeS000G032082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G032082P04LogValue : QI := ⟨((1108926465011 : Rat) / 1099511627776), ((554463233267 : Rat) / 549755813888)⟩
theorem q11EdgeS000G032082P04LogValue_exact : logI q11EdgeS000G032082P04LogArgument = q11EdgeS000G032082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082P04LogArgument q11EdgeS000G032082P04LogK q11EdgeS000G032082P04LogPositive q11EdgeS000G032082P04LogValue q11EdgeS000G032082P04LogK_exact q11EdgeS000G032082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P04LogArgument = N3.frac (249662419371463764533749263084889) (91062577736614349865085506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91062577736614349865085506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91062577736614349865085506249999 rfl
  have hInt7 : (0 : Int) * 91062577736614349865085506250000 < (249662419371463764533749263084889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249662419371463764533749263084888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P04LogPositive.lo = N3.frac (1108926465011) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G032082P04LogPositive.hi = N3.frac (554463233267) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G032082P04LogValue.lo = N3.frac (1108926465011) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G032082P04LogValue.hi = N3.frac (554463233267) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1108926465011 : Int) * 1099511627776 = (1108926465011 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G032082P04LogPositive.lo = q11EdgeS000G032082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554463233267 : Int) * 549755813888 = (554463233267 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G032082P04LogPositive.hi = q11EdgeS000G032082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082P04AtanMagnitude : Rat := ((15791324765366917 : Rat) / 544501171875000)
def q11EdgeS000G032082P04AtanReduced : Rat := ((544501171875000 : Rat) / 15791324765366917)
def q11EdgeS000G032082P04AtanRatio : Rat := ((544501171875000 : Rat) / 15791324765366917)
def q11EdgeS000G032082P04AtanDown : Rat := ((18956147717 : Rat) / 549755813888)
def q11EdgeS000G032082P04AtanUp : Rat := ((37912295435 : Rat) / 1099511627776)
def q11EdgeS000G032082P04AtanIndex : Nat := 0
theorem q11EdgeS000G032082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082P04AtanArgument = q11EdgeS000G032082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082P04AtanArgument = N3.frac (15791324765366917) (544501171875000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (544501171875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544501171874999 rfl
  have hInt5 : (0 : Int) * 544501171875000 ≤ (15791324765366917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15791324765366917 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082P04AtanMagnitude = N3.frac (15791324765366917) (544501171875000) := rfl
  have hInt8 : (544501171875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (544501171875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15791324765366917 : Int) * 544501171875000 = (15791324765366917 : Int) * 544501171875000 := rfl
  have hBridge11 : q11EdgeS000G032082P04AtanArgument = q11EdgeS000G032082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082P04AtanMagnitude = q11EdgeS000G032082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G032082P04AtanMagnitude = N3.frac (15791324765366917) (544501171875000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (544501171875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544501171874999 rfl
  have hInt5 : (1 : Int) * 544501171875000 < (15791324765366917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15246823593491916 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (544501171875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15791324765366917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15791324765366917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 544501171875000 * (15791324765366917 : Int) = (544501171875000 : Int) * 1 * (15791324765366917 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082P04AtanMagnitude) = N3.frac (544501171875000) (15791324765366917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082P04AtanReduced = N3.frac (544501171875000) (15791324765366917) := rfl
  have hInt14 : (15791324765366917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15791324765366917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (544501171875000 : Int) * 15791324765366917 = (544501171875000 : Int) * 15791324765366917 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082P04AtanMagnitude) = q11EdgeS000G032082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082P04AtanIndex_exact : atIdx q11EdgeS000G032082P04AtanReduced = q11EdgeS000G032082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G032082P04AtanReduced = N3.frac (544501171875000) (15791324765366917) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (15791324765366917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15791324765366916 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (544501171875000 : Int) * 8 < (1 : Int) * 15791324765366917 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11435315390366916 rfl
  have hBridge13 : q11EdgeS000G032082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082P04AtanIndex]
theorem q11EdgeS000G032082P04AtanRatio_exact : (q11EdgeS000G032082P04AtanReduced - (q11EdgeS000G032082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082P04AtanReduced * ((q11EdgeS000G032082P04AtanIndex : Rat) / 4)) = q11EdgeS000G032082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G032082P04AtanReduced = N3.frac (544501171875000) (15791324765366917) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15791324765366917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15791324765366917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((544501171875000 : Int) * 1 - (0 : Int) * 15791324765366917) * (15791324765366917 : Int) = (544501171875000 : Int) * 15791324765366917 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082P04AtanReduced - ((q11EdgeS000G032082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (544501171875000) (15791324765366917) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15791324765366917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (544501171875000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15791324765366917 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082P04AtanReduced * ((q11EdgeS000G032082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082P04AtanReduced * ((q11EdgeS000G032082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15791324765366917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15791324765366917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (544501171875000 : Int) * 1 * (15791324765366917 : Int) = (544501171875000 : Int) * 15791324765366917 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P04AtanReduced - ((q11EdgeS000G032082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P04AtanReduced * ((q11EdgeS000G032082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (544501171875000) (15791324765366917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082P04AtanRatio = N3.frac (544501171875000) (15791324765366917) := rfl
  have hInt35 : (15791324765366917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15791324765366917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (544501171875000 : Int) * 15791324765366917 = (544501171875000 : Int) * 15791324765366917 := rfl
  have hBridge38 : ((q11EdgeS000G032082P04AtanReduced - ((q11EdgeS000G032082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P04AtanReduced * ((q11EdgeS000G032082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082P04AtanDown_exact : rdn q11EdgeS000G032082P04AtanRatio = q11EdgeS000G032082P04AtanDown := by
  have hBridge1 : q11EdgeS000G032082P04AtanRatio = N3.frac (544501171875000) (15791324765366917) := rfl
  have hInt2 : 0 < (15791324765366917 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37912295434 : Int) * 15791324765366917 ≤ (544501171875000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15389511286243022 rfl
  have hInt4 : (544501171875000 : Int) * 1099511627776 < ((37912295434 : Int)+1) * 15791324765366917 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401813479123894 rfl
  have hBridge5 : (rdn q11EdgeS000G032082P04AtanRatio) = N3.frac (37912295434) 1099511627776 := root129_rdn_cert (37912295434 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37912295434 : Int) * 549755813888 = (18956147717 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082P04AtanRatio) = q11EdgeS000G032082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082P04AtanUp_exact : rup q11EdgeS000G032082P04AtanRatio = q11EdgeS000G032082P04AtanUp := by
  have hBridge1 : q11EdgeS000G032082P04AtanRatio = N3.frac (544501171875000) (15791324765366917) := rfl
  have hInt2 : 0 < (15791324765366917 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37912295435 : Int)-1) * 15791324765366917 < (544501171875000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15389511286243021 rfl
  have hInt4 : (544501171875000 : Int) * 1099511627776 ≤ (37912295435 : Int) * 15791324765366917 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401813479123895 rfl
  have hBridge5 : (rup q11EdgeS000G032082P04AtanRatio) = N3.frac (37912295435) 1099511627776 := root129_rup_cert (37912295435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P04AtanUp = N3.frac (37912295435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37912295435 : Int) * 1099511627776 = (37912295435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082P04AtanRatio) = q11EdgeS000G032082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082P04AtanH0 : Rat := ((8734328455558116459868378690515250233631304096095795125881821432578461283986622147967230753677570055943794102835784789917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G032082P04AtanH1 : Rat := ((9630103914173985834062488750569580709219844150365523111572652449853955541060632669266038575770587 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G032082P04AtanH2 : Rat := ((19115408452591582137461236044900481098694093425454199066047845435748077037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G032082P04AtanH3 : Rat := ((9034687123024470865323332841451717476938419464655 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G032082P04AtanH4 : Rat := ((3321311984113811711633183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G032082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P04AtanP1 : Rat := ((359335536268724312089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G032082P04AtanP2 : Rat := ((129122027625531685513676945315706271543921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G032082P04AtanP3 : Rat := ((46398133040925463548248396758397526034738438824479206674760969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G032082P04AtanP4 : Rat := ((16672498018128567763794896386245932998564204252482000541483995094853982553032054241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G032082P04AtanP5 : Rat := ((5991021016283472175042375710500749933342125951692249807374355679195538751496508401336354913079260019449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G032082P04AtanP6 : Rat := ((2152786749683419203271455626304802812928053739786820092632055125557789455269200168436343348412090411896056377123593285818961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G032082P04AtanH6_exact : hsum (-q11EdgeS000G032082P04AtanDown ^ 2) 6 0 = q11EdgeS000G032082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18956147717 : Int) * (18956147717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04AtanDown ^ 2) = (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) := pow_two q11EdgeS000G032082P04AtanDown
  have hBridge8 : (q11EdgeS000G032082P04AtanDown ^ 2) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P04AtanDown ^ 2)) = N3.frac (-359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082P04AtanH5_exact : hsum (-q11EdgeS000G032082P04AtanDown ^ 2) 5 1 = q11EdgeS000G032082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18956147717 : Int) * (18956147717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04AtanDown ^ 2) = (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) := pow_two q11EdgeS000G032082P04AtanDown
  have hBridge8 : (q11EdgeS000G032082P04AtanDown ^ 2) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P04AtanDown ^ 2)) = N3.frac (-359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-359335536268724312089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH6)) = q11EdgeS000G032082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P04AtanDown ^ 2) 5 0 q11EdgeS000G032082P04AtanH6 q11EdgeS000G032082P04AtanH5 q11EdgeS000G032082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e9fae843a44ff8a1 : q11EdgeS000G032082P04AtanH4 = N3.frac (3321311984113811711633183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanH4_exact : hsum (-q11EdgeS000G032082P04AtanDown ^ 2) 4 2 = q11EdgeS000G032082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18956147717 : Int) * (18956147717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04AtanDown ^ 2) = (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) := pow_two q11EdgeS000G032082P04AtanDown
  have hBridge8 : (q11EdgeS000G032082P04AtanDown ^ 2) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P04AtanDown ^ 2)) = N3.frac (-359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P04AtanH4 = N3.frac (3321311984113811711633183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e9fae843a44ff8a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-359335536268724312089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-359335536268724312089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH5) = N3.frac (-359335536268724312089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-359335536268724312089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321311984113811711633183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH5)) = N3.frac (3321311984113811711633183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321311984113811711633183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321311984113811711633183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH5)) = q11EdgeS000G032082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P04AtanDown ^ 2) 4 1 q11EdgeS000G032082P04AtanH5 q11EdgeS000G032082P04AtanH4 q11EdgeS000G032082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8deea433903066c6 : q11EdgeS000G032082P04AtanH3 = N3.frac (9034687123024470865323332841451717476938419464655) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanH3_exact : hsum (-q11EdgeS000G032082P04AtanDown ^ 2) 3 3 = q11EdgeS000G032082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18956147717 : Int) * (18956147717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04AtanDown ^ 2) = (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) := pow_two q11EdgeS000G032082P04AtanDown
  have hBridge8 : (q11EdgeS000G032082P04AtanDown ^ 2) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P04AtanDown ^ 2)) = N3.frac (-359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P04AtanH3 = N3.frac (9034687123024470865323332841451717476938419464655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8deea433903066c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P04AtanH4 = N3.frac (3321311984113811711633183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e9fae843a44ff8a1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-359335536268724312089 : Int) * (3321311984113811711633183 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1193465422927277294566722997183386740380449287 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH4) = N3.frac (-1193465422927277294566722997183386740380449287) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1193465422927277294566722997183386740380449287 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9034687123024470865323332841451717476938419464655 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH4)) = N3.frac (9034687123024470865323332841451717476938419464655) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9034687123024470865323332841451717476938419464655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9034687123024470865323332841451717476938419464655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH4)) = q11EdgeS000G032082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P04AtanDown ^ 2) 3 2 q11EdgeS000G032082P04AtanH4 q11EdgeS000G032082P04AtanH3 q11EdgeS000G032082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5c72565935ce67ac : q11EdgeS000G032082P04AtanH2 = N3.frac (19115408452591582137461236044900481098694093425454199066047845435748077037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanH2_exact : hsum (-q11EdgeS000G032082P04AtanDown ^ 2) 2 4 = q11EdgeS000G032082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18956147717 : Int) * (18956147717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04AtanDown ^ 2) = (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) := pow_two q11EdgeS000G032082P04AtanDown
  have hBridge8 : (q11EdgeS000G032082P04AtanDown ^ 2) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P04AtanDown ^ 2)) = N3.frac (-359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P04AtanH2 = N3.frac (19115408452591582137461236044900481098694093425454199066047845435748077037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5c72565935ce67ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P04AtanH3 = N3.frac (9034687123024470865323332841451717476938419464655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8deea433903066c6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-359335536268724312089 : Int) * (9034687123024470865323332841451717476938419464655 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3246484142372136261581441066286691100076129080422492972534342524714295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH3) = N3.frac (-3246484142372136261581441066286691100076129080422492972534342524714295) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3246484142372136261581441066286691100076129080422492972534342524714295 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19115408452591582137461236044900481098694093425454199066047845435748077037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH3)) = N3.frac (19115408452591582137461236044900481098694093425454199066047845435748077037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19115408452591582137461236044900481098694093425454199066047845435748077037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19115408452591582137461236044900481098694093425454199066047845435748077037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH3)) = q11EdgeS000G032082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P04AtanDown ^ 2) 2 3 q11EdgeS000G032082P04AtanH3 q11EdgeS000G032082P04AtanH2 q11EdgeS000G032082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e743bc859a600c3 : q11EdgeS000G032082P04AtanH1 = N3.frac (9630103914173985834062488750569580709219844150365523111572652449853955541060632669266038575770587) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanH1_exact : hsum (-q11EdgeS000G032082P04AtanDown ^ 2) 1 5 = q11EdgeS000G032082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18956147717 : Int) * (18956147717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04AtanDown ^ 2) = (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) := pow_two q11EdgeS000G032082P04AtanDown
  have hBridge8 : (q11EdgeS000G032082P04AtanDown ^ 2) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P04AtanDown ^ 2)) = N3.frac (-359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P04AtanH1 = N3.frac (9630103914173985834062488750569580709219844150365523111572652449853955541060632669266038575770587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e743bc859a600c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P04AtanH2 = N3.frac (19115408452591582137461236044900481098694093425454199066047845435748077037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5c72565935ce67ac
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-359335536268724312089 : Int) * (19115408452591582137461236044900481098694093425454199066047845435748077037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-6868845547307701743175587812578245335326643860781377836851679187699862363741687282872402400293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH2) = N3.frac (-6868845547307701743175587812578245335326643860781377836851679187699862363741687282872402400293) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-6868845547307701743175587812578245335326643860781377836851679187699862363741687282872402400293 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9630103914173985834062488750569580709219844150365523111572652449853955541060632669266038575770587 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH2)) = N3.frac (9630103914173985834062488750569580709219844150365523111572652449853955541060632669266038575770587) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9630103914173985834062488750569580709219844150365523111572652449853955541060632669266038575770587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9630103914173985834062488750569580709219844150365523111572652449853955541060632669266038575770587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH2)) = q11EdgeS000G032082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P04AtanDown ^ 2) 1 4 q11EdgeS000G032082P04AtanH2 q11EdgeS000G032082P04AtanH1 q11EdgeS000G032082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1ca1f995a0a00418 : q11EdgeS000G032082P04AtanH0 = N3.frac (8734328455558116459868378690515250233631304096095795125881821432578461283986622147967230753677570055943794102835784789917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanH0_exact : hsum (-q11EdgeS000G032082P04AtanDown ^ 2) 0 6 = q11EdgeS000G032082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18956147717 : Int) * (18956147717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P04AtanDown ^ 2) = (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) := pow_two q11EdgeS000G032082P04AtanDown
  have hBridge8 : (q11EdgeS000G032082P04AtanDown ^ 2) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P04AtanDown ^ 2)) = N3.frac (-359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P04AtanH0 = N3.frac (8734328455558116459868378690515250233631304096095795125881821432578461283986622147967230753677570055943794102835784789917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1ca1f995a0a00418
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P04AtanH1 = N3.frac (9630103914173985834062488750569580709219844150365523111572652449853955541060632669266038575770587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e743bc859a600c3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-359335536268724312089 : Int) * (9630103914173985834062488750569580709219844150365523111572652449853955541060632669266038575770587 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3460438554323250246621242092597563783178884522622327202392112747069976060599277219996931005708836561483720294654726243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH1) = N3.frac (-3460438554323250246621242092597563783178884522622327202392112747069976060599277219996931005708836561483720294654726243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3460438554323250246621242092597563783178884522622327202392112747069976060599277219996931005708836561483720294654726243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734328455558116459868378690515250233631304096095795125881821432578461283986622147967230753677570055943794102835784789917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH1)) = N3.frac (8734328455558116459868378690515250233631304096095795125881821432578461283986622147967230753677570055943794102835784789917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734328455558116459868378690515250233631304096095795125881821432578461283986622147967230753677570055943794102835784789917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734328455558116459868378690515250233631304096095795125881821432578461283986622147967230753677570055943794102835784789917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P04AtanDown ^ 2)) * q11EdgeS000G032082P04AtanH1)) = q11EdgeS000G032082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P04AtanDown ^ 2) 0 5 q11EdgeS000G032082P04AtanH1 q11EdgeS000G032082P04AtanH0 q11EdgeS000G032082P04AtanH1_exact hBridge33
theorem q11EdgeS000G032082P04AtanP0_exact : (q11EdgeS000G032082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G032082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a476cb59a1b546d2 : q11EdgeS000G032082P04AtanP1 = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanP1_exact : (q11EdgeS000G032082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G032082P04AtanP1 = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a476cb59a1b546d2
  have hBridge2 : q11EdgeS000G032082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18956147717 : Int) * (18956147717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P04AtanDown ^ 2) = (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) := pow_two q11EdgeS000G032082P04AtanDown
  have hBridge10 : (q11EdgeS000G032082P04AtanDown ^ 2) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (359335536268724312089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P04AtanP0 * (q11EdgeS000G032082P04AtanDown ^ 2)) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (359335536268724312089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (359335536268724312089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P04AtanP0 * (q11EdgeS000G032082P04AtanDown ^ 2)) = q11EdgeS000G032082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P04AtanDown ^ 2) 0 q11EdgeS000G032082P04AtanP0 q11EdgeS000G032082P04AtanP1 q11EdgeS000G032082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d9d0cf550daec8c9 : q11EdgeS000G032082P04AtanP2 = N3.frac (129122027625531685513676945315706271543921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanP2_exact : (q11EdgeS000G032082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G032082P04AtanP2 = N3.frac (129122027625531685513676945315706271543921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9d0cf550daec8c9
  have hBridge2 : q11EdgeS000G032082P04AtanP1 = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a476cb59a1b546d2
  have hBridge3 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18956147717 : Int) * (18956147717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P04AtanDown ^ 2) = (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) := pow_two q11EdgeS000G032082P04AtanDown
  have hBridge10 : (q11EdgeS000G032082P04AtanDown ^ 2) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (359335536268724312089 : Int) * (359335536268724312089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (129122027625531685513676945315706271543921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P04AtanP1 * (q11EdgeS000G032082P04AtanDown ^ 2)) = N3.frac (129122027625531685513676945315706271543921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129122027625531685513676945315706271543921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (129122027625531685513676945315706271543921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P04AtanP1 * (q11EdgeS000G032082P04AtanDown ^ 2)) = q11EdgeS000G032082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P04AtanDown ^ 2) 1 q11EdgeS000G032082P04AtanP1 q11EdgeS000G032082P04AtanP2 q11EdgeS000G032082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8608f44686d79a48 : q11EdgeS000G032082P04AtanP3 = N3.frac (46398133040925463548248396758397526034738438824479206674760969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanP3_exact : (q11EdgeS000G032082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G032082P04AtanP3 = N3.frac (46398133040925463548248396758397526034738438824479206674760969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8608f44686d79a48
  have hBridge2 : q11EdgeS000G032082P04AtanP2 = N3.frac (129122027625531685513676945315706271543921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9d0cf550daec8c9
  have hBridge3 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18956147717 : Int) * (18956147717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P04AtanDown ^ 2) = (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) := pow_two q11EdgeS000G032082P04AtanDown
  have hBridge10 : (q11EdgeS000G032082P04AtanDown ^ 2) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129122027625531685513676945315706271543921 : Int) * (359335536268724312089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (46398133040925463548248396758397526034738438824479206674760969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P04AtanP2 * (q11EdgeS000G032082P04AtanDown ^ 2)) = N3.frac (46398133040925463548248396758397526034738438824479206674760969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46398133040925463548248396758397526034738438824479206674760969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (46398133040925463548248396758397526034738438824479206674760969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P04AtanP2 * (q11EdgeS000G032082P04AtanDown ^ 2)) = q11EdgeS000G032082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P04AtanDown ^ 2) 2 q11EdgeS000G032082P04AtanP2 q11EdgeS000G032082P04AtanP3 q11EdgeS000G032082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_312c195d1b54d994 : q11EdgeS000G032082P04AtanP4 = N3.frac (16672498018128567763794896386245932998564204252482000541483995094853982553032054241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanP4_exact : (q11EdgeS000G032082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G032082P04AtanP4 = N3.frac (16672498018128567763794896386245932998564204252482000541483995094853982553032054241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_312c195d1b54d994
  have hBridge2 : q11EdgeS000G032082P04AtanP3 = N3.frac (46398133040925463548248396758397526034738438824479206674760969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8608f44686d79a48
  have hBridge3 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18956147717 : Int) * (18956147717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P04AtanDown ^ 2) = (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) := pow_two q11EdgeS000G032082P04AtanDown
  have hBridge10 : (q11EdgeS000G032082P04AtanDown ^ 2) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46398133040925463548248396758397526034738438824479206674760969 : Int) * (359335536268724312089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (16672498018128567763794896386245932998564204252482000541483995094853982553032054241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P04AtanP3 * (q11EdgeS000G032082P04AtanDown ^ 2)) = N3.frac (16672498018128567763794896386245932998564204252482000541483995094853982553032054241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16672498018128567763794896386245932998564204252482000541483995094853982553032054241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (16672498018128567763794896386245932998564204252482000541483995094853982553032054241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P04AtanP3 * (q11EdgeS000G032082P04AtanDown ^ 2)) = q11EdgeS000G032082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P04AtanDown ^ 2) 3 q11EdgeS000G032082P04AtanP3 q11EdgeS000G032082P04AtanP4 q11EdgeS000G032082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c93693f2979c4ec9 : q11EdgeS000G032082P04AtanP5 = N3.frac (5991021016283472175042375710500749933342125951692249807374355679195538751496508401336354913079260019449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanP5_exact : (q11EdgeS000G032082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G032082P04AtanP5 = N3.frac (5991021016283472175042375710500749933342125951692249807374355679195538751496508401336354913079260019449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c93693f2979c4ec9
  have hBridge2 : q11EdgeS000G032082P04AtanP4 = N3.frac (16672498018128567763794896386245932998564204252482000541483995094853982553032054241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_312c195d1b54d994
  have hBridge3 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18956147717 : Int) * (18956147717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P04AtanDown ^ 2) = (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) := pow_two q11EdgeS000G032082P04AtanDown
  have hBridge10 : (q11EdgeS000G032082P04AtanDown ^ 2) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16672498018128567763794896386245932998564204252482000541483995094853982553032054241 : Int) * (359335536268724312089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5991021016283472175042375710500749933342125951692249807374355679195538751496508401336354913079260019449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P04AtanP4 * (q11EdgeS000G032082P04AtanDown ^ 2)) = N3.frac (5991021016283472175042375710500749933342125951692249807374355679195538751496508401336354913079260019449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5991021016283472175042375710500749933342125951692249807374355679195538751496508401336354913079260019449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5991021016283472175042375710500749933342125951692249807374355679195538751496508401336354913079260019449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P04AtanP4 * (q11EdgeS000G032082P04AtanDown ^ 2)) = q11EdgeS000G032082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P04AtanDown ^ 2) 4 q11EdgeS000G032082P04AtanP4 q11EdgeS000G032082P04AtanP5 q11EdgeS000G032082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7ff4cc9c8b49b605 : q11EdgeS000G032082P04AtanP6 = N3.frac (2152786749683419203271455626304802812928053739786820092632055125557789455269200168436343348412090411896056377123593285818961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanP6_exact : (q11EdgeS000G032082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G032082P04AtanP6 = N3.frac (2152786749683419203271455626304802812928053739786820092632055125557789455269200168436343348412090411896056377123593285818961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7ff4cc9c8b49b605
  have hBridge2 : q11EdgeS000G032082P04AtanP5 = N3.frac (5991021016283472175042375710500749933342125951692249807374355679195538751496508401336354913079260019449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c93693f2979c4ec9
  have hBridge3 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18956147717 : Int) * (18956147717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (359335536268724312089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P04AtanDown ^ 2) = (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanDown) := pow_two q11EdgeS000G032082P04AtanDown
  have hBridge10 : (q11EdgeS000G032082P04AtanDown ^ 2) = N3.frac (359335536268724312089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5991021016283472175042375710500749933342125951692249807374355679195538751496508401336354913079260019449 : Int) * (359335536268724312089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2152786749683419203271455626304802812928053739786820092632055125557789455269200168436343348412090411896056377123593285818961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P04AtanP5 * (q11EdgeS000G032082P04AtanDown ^ 2)) = N3.frac (2152786749683419203271455626304802812928053739786820092632055125557789455269200168436343348412090411896056377123593285818961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2152786749683419203271455626304802812928053739786820092632055125557789455269200168436343348412090411896056377123593285818961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2152786749683419203271455626304802812928053739786820092632055125557789455269200168436343348412090411896056377123593285818961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P04AtanP5 * (q11EdgeS000G032082P04AtanDown ^ 2)) = q11EdgeS000G032082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P04AtanDown ^ 2) 5 q11EdgeS000G032082P04AtanP5 q11EdgeS000G032082P04AtanP6 q11EdgeS000G032082P04AtanP5_exact hBridge19
def q11EdgeS000G032082P04AtanSeries : QI := ⟨((50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231 : Rat) / (3465 * 2 ^ 507)), ((50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS000G032082P04AtanShifted : QI := ⟨((50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231 : Rat) / (3465 * 2 ^ 507)), ((50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS000G032082P04AtanPositive : QI := ⟨((42542728232706350885086066300433724798768564346404600457707021913745860378100422531888385637152986604291534765009048934069885946295446419696332139781391481737959490933267 : Rat) / (66089630126953125 * 2 ^ 507)), ((42542728232731535847436291263900949744343324686734239350266222018388921146573519332989225727896812655120014026365947006804469098668228519089639211094689221484721982975469 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS000G032082P04AtanValue : QI := ⟨((844605772601 : Rat) / 549755813888), ((422302886301 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0cd88ff6b1713a71 : q11EdgeS000G032082P04AtanSeries.lo = N3.frac (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55f126e358592bc6 : q11EdgeS000G032082P04AtanSeries.hi = N3.frac (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanSeries_exact : atser q11EdgeS000G032082P04AtanRatio = q11EdgeS000G032082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082P04AtanRatio q11EdgeS000G032082P04AtanDown q11EdgeS000G032082P04AtanUp q11EdgeS000G032082P04AtanH0 q11EdgeS000G032082P04AtanP6 q11EdgeS000G032082P04AtanSeries
    q11EdgeS000G032082P04AtanDown_exact q11EdgeS000G032082P04AtanUp_exact q11EdgeS000G032082P04AtanH0_exact q11EdgeS000G032082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P04AtanDown = N3.frac (18956147717) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082P04AtanUp = N3.frac (37912295435) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082P04AtanH0 = N3.frac (8734328455558116459868378690515250233631304096095795125881821432578461283986622147967230753677570055943794102835784789917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1ca1f995a0a00418
  have hBridge7 : q11EdgeS000G032082P04AtanP6 = N3.frac (2152786749683419203271455626304802812928053739786820092632055125557789455269200168436343348412090411896056377123593285818961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7ff4cc9c8b49b605
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (18956147717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18956147717 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18956147717 : Int) * (8734328455558116459868378690515250233631304096095795125881821432578461283986622147967230753677570055943794102835784789917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (165569220412356125291554088834702110269933761760939055388784416960973868291815896088730657442137258970086514862788625071288464169489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanH0) = N3.frac (165569220412356125291554088834702110269933761760939055388784416960973868291815896088730657442137258970086514862788625071288464169489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18956147717 : Int) * (2152786749683419203271455626304802812928053739786820092632055125557789455269200168436343348412090411896056377123593285818961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (40808543630199197402848162501844592988421303984713241765636860289360438934067922393320605423829983236661018734514693891813626035462037 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanP6) = N3.frac (40808543630199197402848162501844592988421303984713241765636860289360438934067922393320605423829983236661018734514693891813626035462037) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (40808543630199197402848162501844592988421303984713241765636860289360438934067922393320605423829983236661018734514693891813626035462037 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3139118740784553646372935577064968691417023383439480135818220022258495302620609414870815801833075633589309133424207222447202002727849 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanP6) / (13 : Rat)) = N3.frac (3139118740784553646372935577064968691417023383439480135818220022258495302620609414870815801833075633589309133424207222447202002727849) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((165569220412356125291554088834702110269933761760939055388784416960973868291815896088730657442137258970086514862788625071288464169489 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (3139118740784553646372935577064968691417023383439480135818220022258495302620609414870815801833075633589309133424207222447202002727849 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanH0) - ((q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanP6) / (13 : Rat))) = N3.frac (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((165569220412356125291554088834702110269933761760939055388784416960973868291815896088730657442137258970086514862788625071288464169489 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (3139118740784553646372935577064968691417023383439480135818220022258495302620609414870815801833075633589309133424207222447202002727849 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (50040226372490704957514555212567328937130237979728874563958002501673933220936844005101657300223403582357420130006481449713368801129374046543260575811762801 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanH0) + ((q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanP6) / (13 : Rat))) = N3.frac (50040226372490704957514555212567328937130237979728874563958002501673933220936844005101657300223403582357420130006481449713368801129374046543260575811762801) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37912295435 : Int) * 549755813888 - (18956147717 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G032082P04AtanUp - q11EdgeS000G032082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((50040226372490704957514555212567328937130237979728874563958002501673933220936844005101657300223403582357420130006481449713368801129374046543260575811762801 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanH0) + ((q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P04AtanUp - q11EdgeS000G032082P04AtanDown)) = N3.frac (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082P04AtanSeries.lo = N3.frac (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0cd88ff6b1713a71
  have hBridge52 : q11EdgeS000G032082P04AtanSeries.hi = N3.frac (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55f126e358592bc6
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanH0) - ((q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanP6) / (13 : Rat))) = q11EdgeS000G032082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanH0) + ((q11EdgeS000G032082P04AtanDown * q11EdgeS000G032082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P04AtanUp - q11EdgeS000G032082P04AtanDown)) = q11EdgeS000G032082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_48381402d2365883 : q11EdgeS000G032082P04AtanShifted.lo = N3.frac (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c005bc03483ce9d4 : q11EdgeS000G032082P04AtanShifted.hi = N3.frac (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanShifted_exact : atanS q11EdgeS000G032082P04AtanReduced = q11EdgeS000G032082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082P04AtanReduced q11EdgeS000G032082P04AtanRatio q11EdgeS000G032082P04AtanIndex q11EdgeS000G032082P04AtanSeries q11EdgeS000G032082P04AtanShifted
    q11EdgeS000G032082P04AtanIndex_exact q11EdgeS000G032082P04AtanRatio_exact q11EdgeS000G032082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P04AtanSeries.lo = N3.frac (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0cd88ff6b1713a71
  have hBridge5 : q11EdgeS000G032082P04AtanSeries.hi = N3.frac (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55f126e358592bc6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082P04AtanSeries.lo) = N3.frac (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082P04AtanSeries.hi) = N3.frac (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082P04AtanShifted.lo = N3.frac (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48381402d2365883
  have hBridge17 : q11EdgeS000G032082P04AtanShifted.hi = N3.frac (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c005bc03483ce9d4
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082P04AtanSeries.lo) = q11EdgeS000G032082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082P04AtanSeries.hi) = q11EdgeS000G032082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d39848eca5e1165d : q11EdgeS000G032082P04AtanPositive.lo = N3.frac (42542728232706350885086066300433724798768564346404600457707021913745860378100422531888385637152986604291534765009048934069885946295446419696332139781391481737959490933267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_795dfe0684aa534c : q11EdgeS000G032082P04AtanPositive.hi = N3.frac (42542728232731535847436291263900949744343324686734239350266222018388921146573519332989225727896812655120014026365947006804469098668228519089639211094689221484721982975469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P04AtanPositive_exact : atanP q11EdgeS000G032082P04AtanMagnitude = q11EdgeS000G032082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082P04AtanMagnitude q11EdgeS000G032082P04AtanReduced q11EdgeS000G032082P04AtanShifted q11EdgeS000G032082P04AtanPositive
    q11EdgeS000G032082P04AtanReduced_exact q11EdgeS000G032082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P04AtanMagnitude = N3.frac (15791324765366917) (544501171875000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (544501171875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544501171874999 rfl
  have hInt7 : (1 : Int) * 544501171875000 < (15791324765366917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15246823593491916 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082P04AtanShifted.lo = N3.frac (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48381402d2365883
  have hBridge24 : q11EdgeS000G032082P04AtanShifted.hi = N3.frac (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c005bc03483ce9d4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (50040226373811122282568865891490331183374539890058329222690195499443339820680729878516023495745481298069700364389879925828563374900458914185928289262238321 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42542728232706350885086066300433724798768564346404600457707021913745860378100422531888385637152986604291534765009048934069885946295446419696332139781391481737959490933267 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P04AtanShifted.hi) = N3.frac (42542728232706350885086066300433724798768564346404600457707021913745860378100422531888385637152986604291534765009048934069885946295446419696332139781391481737959490933267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (50040226372490704935760462338930372167765794430668641532438030454438335879716579250850284853062580337302666623303267308939456506499617994984150696907769231 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42542728232731535847436291263900949744343324686734239350266222018388921146573519332989225727896812655120014026365947006804469098668228519089639211094689221484721982975469 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P04AtanShifted.lo) = N3.frac (42542728232731535847436291263900949744343324686734239350266222018388921146573519332989225727896812655120014026365947006804469098668228519089639211094689221484721982975469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082P04AtanPositive.lo = N3.frac (42542728232706350885086066300433724798768564346404600457707021913745860378100422531888385637152986604291534765009048934069885946295446419696332139781391481737959490933267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d39848eca5e1165d
  have hBridge46 : q11EdgeS000G032082P04AtanPositive.hi = N3.frac (42542728232731535847436291263900949744343324686734239350266222018388921146573519332989225727896812655120014026365947006804469098668228519089639211094689221484721982975469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_795dfe0684aa534c
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (42542728232706350885086066300433724798768564346404600457707021913745860378100422531888385637152986604291534765009048934069885946295446419696332139781391481737959490933267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42542728232706350885086066300433724798768564346404600457707021913745860378100422531888385637152986604291534765009048934069885946295446419696332139781391481737959490933267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P04AtanShifted.hi) = q11EdgeS000G032082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (42542728232731535847436291263900949744343324686734239350266222018388921146573519332989225727896812655120014026365947006804469098668228519089639211094689221484721982975469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42542728232731535847436291263900949744343324686734239350266222018388921146573519332989225727896812655120014026365947006804469098668228519089639211094689221484721982975469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P04AtanShifted.lo) = q11EdgeS000G032082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082P04AtanValue_exact : atanI q11EdgeS000G032082P04AtanArgument = q11EdgeS000G032082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082P04AtanArgument q11EdgeS000G032082P04AtanMagnitude q11EdgeS000G032082P04AtanPositive q11EdgeS000G032082P04AtanValue
    q11EdgeS000G032082P04AtanMagnitude_exact q11EdgeS000G032082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P04AtanArgument = N3.frac (15791324765366917) (544501171875000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (544501171875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544501171874999 rfl
  have hInt7 : (0 : Int) * 544501171875000 ≤ (15791324765366917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15791324765366917 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P04AtanPositive.lo = N3.frac (42542728232706350885086066300433724798768564346404600457707021913745860378100422531888385637152986604291534765009048934069885946295446419696332139781391481737959490933267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d39848eca5e1165d
  have hBridge10 : q11EdgeS000G032082P04AtanPositive.hi = N3.frac (42542728232731535847436291263900949744343324686734239350266222018388921146573519332989225727896812655120014026365947006804469098668228519089639211094689221484721982975469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_795dfe0684aa534c
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1689211545202 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (42542728232706350885086066300433724798768564346404600457707021913745860378100422531888385637152986604291534765009048934069885946295446419696332139781391481737959490933267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9040377036271209266293812111789416697502376402848031711696433376249303826103620165595516044978387221301347354110838494133156857483545790039461519543617364784712559624192 rfl
  have hInt13 : (42542728232706350885086066300433724798768564346404600457707021913745860378100422531888385637152986604291534765009048934069885946295446419696332139781391481737959490933267 : Int) * 1099511627776 < ((1689211545202 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18650781304451768222953507955367885701009988561847328384884632518411593645923228791119647211636011959674781455708486813598624865982013015941454857646782635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS000G032082P04AtanPositive.lo) = N3.frac (1689211545202) 1099511627776 := root129_rdn_cert (1689211545202 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1689211545204 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (42542728232731535847436291263900949744343324686734239350266222018388921146573519332989225727896812655120014026365947006804469098668228519089639211094689221484721982975469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9040377644721355958685124779089863995919010614196753115716648488328532196079968103704084556978934073506352982810278660624457995707667003553857045857659016168480067026943 rfl
  have hInt17 : (42542728232731535847436291263900949744343324686734239350266222018388921146573519332989225727896812655120014026365947006804469098668228519089639211094689221484721982975469 : Int) * 1099511627776 ≤ (1689211545204 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18650780696001621530562195288067438402593354350498606980864417406332365275946880853011078699635465107469775827009046647107323727757891802427059331332740983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS000G032082P04AtanPositive.hi) = N3.frac (1689211545204) 1099511627776 := root129_rup_cert (1689211545204 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082P04AtanValue.lo = N3.frac (844605772601) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G032082P04AtanValue.hi = N3.frac (422302886301) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689211545202 : Int) * 549755813888 = (844605772601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082P04AtanPositive.lo) = q11EdgeS000G032082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689211545204 : Int) * 274877906944 = (422302886301 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082P04AtanPositive.hi) = q11EdgeS000G032082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082P04 : EV := ⟨⟨((-402783362345 : Rat) / 549755813888), ((-805566723429 : Rat) / 1099511627776)⟩, ⟨((1108926465011 : Rat) / 2199023255552), ((554463233267 : Rat) / 1099511627776)⟩, ⟨((844605772601 : Rat) / 549755813888), ((422302886301 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G032082P04AtU_exact : edge q11EdgeS000G032082P04U q11EdgeS000G032082Y = q11EdgeS000G032082P04 := by
  refine q11Edge082_exact q11EdgeS000G032082P04U q11EdgeS000G032082Y q11EdgeS000G032082P04LogArgument q11EdgeS000G032082P04AtanArgument q11EdgeS000G032082P04LogValue q11EdgeS000G032082P04AtanValue q11EdgeS000G032082P04
    q11EdgeS000G032082P04LogArgument_exact q11EdgeS000G032082P04AtanArgument_exact q11EdgeS000G032082P04LogValue_exact q11EdgeS000G032082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P04U = N3.frac (15791324765366917) (9542671415102500) := rfl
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
  have hInt17 : 0 < (9542671415102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9542671415102499 rfl
  have hInt18 : (0 : Int) * 9542671415102500 ≤ (15791324765366917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15791324765366917 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082P04LogValue.lo = N3.frac (1108926465011) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G032082P04LogValue.hi = N3.frac (554463233267) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1108926465011 : Int) * (2199023255552 : Int) = (1108926465011 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.lo) = N3.frac (1108926465011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554463233267 : Int) * (1099511627776 : Int) = (554463233267 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.hi) = N3.frac (554463233267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082P04AtanValue.lo = N3.frac (844605772601) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G032082P04AtanValue.hi = N3.frac (422302886301) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1108926465011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090096790541 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1090096790541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (20984556361901710329774080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15791324765366917 : Int) * (-1090096790541 : Int) * (20984556361901710329774080000 : Int) = (-17214072445117086091959932097 : Int) * 9542671415102500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.lo) - (1 : Rat))) = N3.frac (-17214072445117086091959932097) (20984556361901710329774080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (844605772601 : Int) * (1049227818095085516488704 : Int) = (91977766590726853359375 : Int) * 3817068566041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082P04AtanValue.lo) = N3.frac (91977766590726853359375) (1049227818095085516488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (20984556361901710329774080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (20984556361901710329774080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-17214072445117086091959932097 : Int) * 1049227818095085516488704 + (91977766590726853359375 : Int) * 20984556361901710329774080000) * (20984556361901710329774080000 : Int) = (-15374517113302549024772432097 : Int) * 20984556361901710329774080000 * 1049227818095085516488704 := rfl
  have hBridge57 : ((q11EdgeS000G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P04AtanValue.lo)) = N3.frac (-15374517113302549024772432097) (20984556361901710329774080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554463233267 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545048394509 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.hi) - (1 : Rat)) = N3.frac (-545048394509) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15791324765366917 : Int) * (-545048394509 : Int) * (10492278180950855164887040000 : Int) = (-8607036210533449237153058753 : Int) * 9542671415102500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.hi) - (1 : Rat))) = N3.frac (-8607036210533449237153058753) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (524613909047542758244352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (422302886301 : Int) * (524613909047542758244352 : Int) = (45988883295417876796875 : Int) * 3817068566041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082P04AtanValue.hi) = N3.frac (45988883295417876796875) (524613909047542758244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (524613909047542758244352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8607036210533449237153058753 : Int) * 524613909047542758244352 + (45988883295417876796875 : Int) * 10492278180950855164887040000) * (10492278180950855164887040000 : Int) = (-7687258544625091701215558753 : Int) * 10492278180950855164887040000 * 524613909047542758244352 := rfl
  have hBridge77 : ((q11EdgeS000G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P04AtanValue.hi)) = N3.frac (-7687258544625091701215558753) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (20984556361901710329774080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-805566724690 : Int) * 20984556361901710329774080000 ≤ (-15374517113302549024772432097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12608788667667250315136073728 rfl
  have hInt80 : (-15374517113302549024772432097 : Int) * 1099511627776 < ((-805566724690 : Int)+1) * 20984556361901710329774080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8375767694234460014638006271 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P04AtanValue.lo))) = N3.frac (-805566724690) 1099511627776 := root129_rdn_cert (-805566724690 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10492278180950855164887040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-805566723429 : Int)-1) * 10492278180950855164887040000 < (-7687258544625091701215558753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8961724977757156502952476671 rfl
  have hInt84 : (-7687258544625091701215558753 : Int) * 1099511627776 ≤ (-805566723429 : Int) * 10492278180950855164887040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1530553203193698661934563328 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P04AtanValue.hi))) = N3.frac (-805566723429) 1099511627776 := root129_rup_cert (-805566723429 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082P04.g.lo = N3.frac (-402783362345) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-805566724690 : Int) * 549755813888 = (-402783362345 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P04AtanValue.lo))) = q11EdgeS000G032082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082P04.g.hi = N3.frac (-805566723429) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-805566723429 : Int) * 1099511627776 = (-805566723429 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P04AtanValue.hi))) = q11EdgeS000G032082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082P04.l.lo = N3.frac (1108926465011) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1108926465011 : Int) * 2199023255552 = (1108926465011 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.lo) = q11EdgeS000G032082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082P04.l.hi = N3.frac (554463233267) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554463233267 : Int) * 1099511627776 = (554463233267 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P04LogValue.hi) = q11EdgeS000G032082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082P04.a.lo = N3.frac (844605772601) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (844605772601 : Int) * 549755813888 = (844605772601 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G032082P04AtanValue.lo = q11EdgeS000G032082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082P04.a.hi = N3.frac (422302886301) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (422302886301 : Int) * 274877906944 = (422302886301 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G032082P04AtanValue.hi = q11EdgeS000G032082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082P04_exact : edge (q11EdgeS000G032082X - pinnedEdge 4) q11EdgeS000G032082Y = q11EdgeS000G032082P04 := by
  rw [q11EdgeS000G032082P04U_exact]
  exact q11EdgeS000G032082P04AtU_exact

end Li2Lean.P0.Q11Data
end
