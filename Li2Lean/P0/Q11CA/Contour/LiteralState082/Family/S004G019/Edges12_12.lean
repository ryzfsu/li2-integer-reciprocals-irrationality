/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G019.Coordinates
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
def q11EdgeS004G019082F03U : Rat := ((1279157037231492275349 : Rat) / 229218770443457005000)
def q11EdgeS004G019082F03LogArgument : Rat := ((1666887956715355891085318635372257233071801 : Rat) / 52541244723610238664621815283570025000000)
def q11EdgeS004G019082F03AtanArgument : Rat := ((1279157037231492275349 : Rat) / 175057792790000000000)
theorem q11EdgeS004G019082F03U_exact : q11EdgeS004G019082X + frequencyEdge 3 = q11EdgeS004G019082F03U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 2 + (7 : Int) * 229218770443457005000) * (229218770443457005000 : Int) = (1279157037231492275349 : Int) * 229218770443457005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G019082X + frequencyEdge 3) = N3.frac (1279157037231492275349) (229218770443457005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082F03U = N3.frac (1279157037231492275349) (229218770443457005000) := rfl
  have hInt9 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1279157037231492275349 : Int) * 229218770443457005000 = (1279157037231492275349 : Int) * 229218770443457005000 := rfl
  have hBridge12 : (q11EdgeS004G019082X + frequencyEdge 3) = q11EdgeS004G019082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082F03LogArgument_exact : q11EdgeS004G019082F03U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082F03LogArgument := by
  have hBridge1 : q11EdgeS004G019082F03U = N3.frac (1279157037231492275349) (229218770443457005000) := rfl
  have hInt2 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279157037231492275349 : Int) * (1279157037231492275349 : Int) * (52541244723610238664621815283570025000000 : Int) = (1636242725898849315101218635372257233071801 : Int) * 229218770443457005000 * 229218770443457005000 := rfl
  have hBridge6 : (q11EdgeS004G019082F03U * q11EdgeS004G019082F03U) = N3.frac (1636242725898849315101218635372257233071801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03U ^ 2) = (q11EdgeS004G019082F03U * q11EdgeS004G019082F03U) := pow_two q11EdgeS004G019082F03U
  have hBridge8 : (q11EdgeS004G019082F03U ^ 2) = N3.frac (1636242725898849315101218635372257233071801) (52541244723610238664621815283570025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt10 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35011558558000000 : Int) * (35011558558000000 : Int) * (2101649788944409546584872611342801 : Int) = (1225809232660263039364000000000000 : Int) * 45843754088691401 * 45843754088691401 := rfl
  have hBridge14 : (q11EdgeS004G019082Y * q11EdgeS004G019082Y) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G019082Y ^ 2) = (q11EdgeS004G019082Y * q11EdgeS004G019082Y) := pow_two q11EdgeS004G019082Y
  have hBridge16 : (q11EdgeS004G019082Y ^ 2) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := hBridge15.trans hBridge14
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1636242725898849315101218635372257233071801 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 52541244723610238664621815283570025000000) * (52541244723610238664621815283570025000000 : Int) = (1666887956715355891085318635372257233071801 : Int) * 52541244723610238664621815283570025000000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082F03U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (1666887956715355891085318635372257233071801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082F03LogArgument = N3.frac (1666887956715355891085318635372257233071801) (52541244723610238664621815283570025000000) := rfl
  have hInt23 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1666887956715355891085318635372257233071801 : Int) * 52541244723610238664621815283570025000000 = (1666887956715355891085318635372257233071801 : Int) * 52541244723610238664621815283570025000000 := rfl
  have hBridge26 : ((q11EdgeS004G019082F03U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082F03AtanArgument_exact : q11EdgeS004G019082F03U / q11EdgeS004G019082Y = q11EdgeS004G019082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G019082F03U = N3.frac (1279157037231492275349) (229218770443457005000) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1279157037231492275349 : Int) * 45843754088691401 * (175057792790000000000 : Int) = (1279157037231492275349 : Int) * 229218770443457005000 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082F03U / q11EdgeS004G019082Y) = N3.frac (1279157037231492275349) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082F03AtanArgument = N3.frac (1279157037231492275349) (175057792790000000000) := rfl
  have hInt10 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1279157037231492275349 : Int) * 175057792790000000000 = (1279157037231492275349 : Int) * 175057792790000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082F03U / q11EdgeS004G019082Y) = q11EdgeS004G019082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082F03LogK : Int := 5
def q11EdgeS004G019082F03LogDown : Rat := ((545036897991 : Rat) / 549755813888)
def q11EdgeS004G019082F03LogUp : Rat := ((1090073795983 : Rat) / 1099511627776)
def q11EdgeS004G019082F03LogY : Rat := ((-4718915897 : Rat) / 1094792711879)
theorem q11EdgeS004G019082F03LogK_exact : logRed q11EdgeS004G019082F03LogArgument = q11EdgeS004G019082F03LogK := by
  have hBridge1 : q11EdgeS004G019082F03LogArgument = N3.frac (1666887956715355891085318635372257233071801) (52541244723610238664621815283570025000000) := rfl
  have hInt2 : (52541244723610238664621815283570025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18680237792173320475038117729644615168201 : Int) * 1666887956715355891085318635372257233071801 + (-592636576619976155618044542273385631883661 : Int) * 52541244723610238664621815283570025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082F03LogArgument.num = (1666887956715355891085318635372257233071801 : Int) ∧ q11EdgeS004G019082F03LogArgument.den = (52541244723610238664621815283570025000000 : Nat) := N3.canonical hInt2 (18680237792173320475038117729644615168201) (-592636576619976155618044542273385631883661) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1666887956715355891085318635372257233071801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1666887956715355891085318635372257233071801 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1666887956715355891085318635372257233071801 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 52541244723610238664621815283570025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (52541244723610238664621815283570025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 52541244723610238664621815283570025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1681319831155527637267898089074240800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1666887956715355891085318635372257233071801 : Int) * 1 * (1681319831155527637267898089074240800000000 : Int) = (1666887956715355891085318635372257233071801 : Int) * 52541244723610238664621815283570025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082F03LogArgument / pow2z (5 : Int)) = N3.frac (1666887956715355891085318635372257233071801) (1681319831155527637267898089074240800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1681319831155527637267898089074240800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1681319831155527637267898089074240799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1666887956715355891085318635372257233071801 : Int) * 3 ≤ (4 : Int) * 1681319831155527637267898089074240800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1724615454476042875815636450180191500784597 rfl
  have hBridge42 : (q11EdgeS004G019082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1681319831155527637267898089074240800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1681319831155527637267898089074240799999999 rfl
  have hInt45 : (2 : Int) * 1681319831155527637267898089074240800000000 ≤ (1666887956715355891085318635372257233071801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1638024207835012398720159727968290099215403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G019082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G019082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1666887956715355891085318635372257233071801 : Int) - (Nat.log2 52541244723610238664621815283570025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G019082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G019082F03LogDown_exact : rdn (q11EdgeS004G019082F03LogArgument / pow2z q11EdgeS004G019082F03LogK) = q11EdgeS004G019082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G019082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G019082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F03LogArgument = N3.frac (1666887956715355891085318635372257233071801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1681319831155527637267898089074240800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1666887956715355891085318635372257233071801 : Int) * 1 * (1681319831155527637267898089074240800000000 : Int) = (1666887956715355891085318635372257233071801 : Int) * 52541244723610238664621815283570025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F03LogArgument / pow2z q11EdgeS004G019082F03LogK) = N3.frac (1666887956715355891085318635372257233071801) (1681319831155527637267898089074240800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1681319831155527637267898089074240800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1090073795982 : Int) * 1681319831155527637267898089074240800000000 ≤ (1666887956715355891085318635372257233071801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 790265123640418646295932975425272593944576 rfl
  have hInt18 : (1666887956715355891085318635372257233071801 : Int) * 1099511627776 < ((1090073795982 : Int)+1) * 1681319831155527637267898089074240800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 891054707515108990971965113648968206055423 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082F03LogArgument / pow2z q11EdgeS004G019082F03LogK)) = N3.frac (1090073795982) 1099511627776 := root129_rdn_cert (1090073795982 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082F03LogDown = N3.frac (545036897991) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1090073795982 : Int) * 549755813888 = (545036897991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082F03LogArgument / pow2z q11EdgeS004G019082F03LogK)) = q11EdgeS004G019082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082F03LogUp_exact : rup (q11EdgeS004G019082F03LogArgument / pow2z q11EdgeS004G019082F03LogK) = q11EdgeS004G019082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G019082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G019082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F03LogArgument = N3.frac (1666887956715355891085318635372257233071801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1681319831155527637267898089074240800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1666887956715355891085318635372257233071801 : Int) * 1 * (1681319831155527637267898089074240800000000 : Int) = (1666887956715355891085318635372257233071801 : Int) * 52541244723610238664621815283570025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F03LogArgument / pow2z q11EdgeS004G019082F03LogK) = N3.frac (1666887956715355891085318635372257233071801) (1681319831155527637267898089074240800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1681319831155527637267898089074240800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1090073795983 : Int)-1) * 1681319831155527637267898089074240800000000 < (1666887956715355891085318635372257233071801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790265123640418646295932975425272593944575 rfl
  have hInt18 : (1666887956715355891085318635372257233071801 : Int) * 1099511627776 ≤ (1090073795983 : Int) * 1681319831155527637267898089074240800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891054707515108990971965113648968206055424 rfl
  have hBridge19 : (rup (q11EdgeS004G019082F03LogArgument / pow2z q11EdgeS004G019082F03LogK)) = N3.frac (1090073795983) 1099511627776 := root129_rup_cert (1090073795983 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082F03LogUp = N3.frac (1090073795983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1090073795983 : Int) * 1099511627776 = (1090073795983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082F03LogArgument / pow2z q11EdgeS004G019082F03LogK)) = q11EdgeS004G019082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082F03LogY_exact : logCoordinate q11EdgeS004G019082F03LogDown = q11EdgeS004G019082F03LogY := by
  have hBridge1 : q11EdgeS004G019082F03LogDown = N3.frac (545036897991) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((545036897991 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-4718915897 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082F03LogDown - (1 : Rat)) = N3.frac (-4718915897) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((545036897991 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1094792711879 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082F03LogDown + (1 : Rat)) = N3.frac (1094792711879) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4718915897 : Int) * 549755813888 * (1094792711879 : Int) = (-4718915897 : Int) * 549755813888 * (1094792711879 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082F03LogDown - (1 : Rat)) / (q11EdgeS004G019082F03LogDown + (1 : Rat))) = N3.frac (-4718915897) (1094792711879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082F03LogDown = ((q11EdgeS004G019082F03LogDown - (1 : Rat)) / (q11EdgeS004G019082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082F03LogDown = N3.frac (-4718915897) (1094792711879) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt23 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4718915897 : Int) * 1094792711879 = (-4718915897 : Int) * 1094792711879 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082F03LogDown = q11EdgeS004G019082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082F03LogH0 : Rat := ((8570869936336516034327900218431437544747473537318987378295532838468009037844124414613856395526599650708562285309777965792428 : Rat) / 8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465)
def q11EdgeS004G019082F03LogH1 : Rat := ((2383647363915733960713741338958528746329028335315417665164387563725624697229816501427102027159414307 : Rat) / 7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865)
def q11EdgeS004G019082F03LogH2 : Rat := ((1193247089475531257839457001115175728180398627403550353607279706972781157728 : Rat) / 5966156271380103880090073458474302814018483827208026597096849559979234858265)
def q11EdgeS004G019082F03LogH3 : Rat := ((142222746377913516935380388198828492748624966485135 : Rat) / 995544838526791356148996339650254454314203949200533)
def q11EdgeS004G019082F03LogH4 : Rat := ((13184482315322312818648532 : Rat) / 118658537116354135663353459)
def q11EdgeS004G019082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082F03LogP1 : Rat := ((22268167242959314609 : Rat) / 1198571081983375107710641)
def q11EdgeS004G019082F03LogP2 : Rat := ((495871272360406242866731961275040822881 : Rat) / 1436572638566798493721495439610756788332184630881)
def q11EdgeS004G019082F03LogP3 : Rat := ((11042144423900554870976012453616134614829777192663124768529 : Rat) / 1721834421754719734513729713845397637523371955904192380114530897540904721)
def q11EdgeS004G019082F03LogP4 : Rat := ((245888318752328188304027268138332252107934624701936511021053053533057613140161 : Rat) / 2063740945878773459001090814458145250457602768787072528131167235332925083988036969449546218836161)
def q11EdgeS004G019082F03LogP5 : Rat := ((5475482205066933130386504632835316872761457620408239358976285544641891605844763167529988811912049 : Rat) / 2473540218435315474649445586458464824558474605421352299517501019826126511351627461915051642632665875716091213344175289201)
def q11EdgeS004G019082F03LogP6 : Rat := ((121928953478278116822117520038590516477441673230130286827842800981067445285717619195320806006803021639772639828823841 : Rat) / 2964713775939410075757044914443446511666153514443274780366591025445556717979021619863011517619344249716044876272210010559977175067907391200087841)
theorem q11EdgeS004G019082F03LogH6_exact : hsum (q11EdgeS004G019082F03LogY ^ 2) 6 0 = q11EdgeS004G019082F03LogH6 := by
  have hBridge1 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt2 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge6 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge8 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082F03LogH5_exact : hsum (q11EdgeS004G019082F03LogY ^ 2) 5 1 = q11EdgeS004G019082F03LogH5 := by
  have hBridge1 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt2 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge6 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge8 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22268167242959314609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1198571081983375107710641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH6)) = q11EdgeS004G019082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F03LogY ^ 2) 5 0 q11EdgeS004G019082F03LogH6 q11EdgeS004G019082F03LogH5 q11EdgeS004G019082F03LogH6_exact hBridge32
theorem q11EdgeS004G019082F03LogH4_exact : hsum (q11EdgeS004G019082F03LogY ^ 2) 4 2 = q11EdgeS004G019082F03LogH4 := by
  have hBridge1 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt2 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge6 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge8 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F03LogH4 = N3.frac (13184482315322312818648532) (118658537116354135663353459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13184281901817126184817051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22268167242959314609 : Int) * (1 : Int) * (13184281901817126184817051 : Int) = (22268167242959314609 : Int) * 1198571081983375107710641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH5) = N3.frac (22268167242959314609) (13184281901817126184817051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13184281901817126184817051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118658537116354135663353459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13184281901817126184817051 + (22268167242959314609 : Int) * 9) * (118658537116354135663353459 : Int) = (13184482315322312818648532 : Int) * 9 * 13184281901817126184817051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH5)) = N3.frac (13184482315322312818648532) (118658537116354135663353459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118658537116354135663353459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118658537116354135663353459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13184482315322312818648532 : Int) * 118658537116354135663353459 = (13184482315322312818648532 : Int) * 118658537116354135663353459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH5)) = q11EdgeS004G019082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F03LogY ^ 2) 4 1 q11EdgeS004G019082F03LogH5 q11EdgeS004G019082F03LogH4 q11EdgeS004G019082F03LogH5_exact hBridge32
theorem q11EdgeS004G019082F03LogH3_exact : hsum (q11EdgeS004G019082F03LogY ^ 2) 3 3 = q11EdgeS004G019082F03LogH3 := by
  have hBridge1 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt2 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge6 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge8 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F03LogH3 = N3.frac (142222746377913516935380388198828492748624966485135) (995544838526791356148996339650254454314203949200533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F03LogH4 = N3.frac (13184482315322312818648532) (118658537116354135663353459) := rfl
  have hInt19 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118658537116354135663353459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (142220691218113050878428048521464922044886278457219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22268167242959314609 : Int) * (13184482315322312818648532 : Int) * (142220691218113050878428048521464922044886278457219 : Int) = (293594257209436707477096766224386248384003988 : Int) * 1198571081983375107710641 * 118658537116354135663353459 := rfl
  have hBridge23 : ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH4) = N3.frac (293594257209436707477096766224386248384003988) (142220691218113050878428048521464922044886278457219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142220691218113050878428048521464922044886278457219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (995544838526791356148996339650254454314203949200533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 142220691218113050878428048521464922044886278457219 + (293594257209436707477096766224386248384003988 : Int) * 7) * (995544838526791356148996339650254454314203949200533 : Int) = (142222746377913516935380388198828492748624966485135 : Int) * 7 * 142220691218113050878428048521464922044886278457219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH4)) = N3.frac (142222746377913516935380388198828492748624966485135) (995544838526791356148996339650254454314203949200533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (995544838526791356148996339650254454314203949200533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (995544838526791356148996339650254454314203949200533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142222746377913516935380388198828492748624966485135 : Int) * 995544838526791356148996339650254454314203949200533 = (142222746377913516935380388198828492748624966485135 : Int) * 995544838526791356148996339650254454314203949200533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH4)) = q11EdgeS004G019082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F03LogY ^ 2) 3 2 q11EdgeS004G019082F03LogH4 q11EdgeS004G019082F03LogH3 q11EdgeS004G019082F03LogH4_exact hBridge32
theorem q11EdgeS004G019082F03LogH2_exact : hsum (q11EdgeS004G019082F03LogY ^ 2) 2 4 = q11EdgeS004G019082F03LogH2 := by
  have hBridge1 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt2 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge6 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge8 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F03LogH2 = N3.frac (1193247089475531257839457001115175728180398627403550353607279706972781157728) (5966156271380103880090073458474302814018483827208026597096849559979234858265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F03LogH3 = N3.frac (142222746377913516935380388198828492748624966485135) (995544838526791356148996339650254454314203949200533) := rfl
  have hInt19 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (995544838526791356148996339650254454314203949200533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1193231254276020776018014691694860562803696765441605319419369911995846971653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22268167242959314609 : Int) * (142222746377913516935380388198828492748624966485135 : Int) * (1193231254276020776018014691694860562803696765441605319419369911995846971653 : Int) = (3167039902096364288461884063033075340372392389006837581958995386837215 : Int) * 1198571081983375107710641 * 995544838526791356148996339650254454314203949200533 := rfl
  have hBridge23 : ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH3) = N3.frac (3167039902096364288461884063033075340372392389006837581958995386837215) (1193231254276020776018014691694860562803696765441605319419369911995846971653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1193231254276020776018014691694860562803696765441605319419369911995846971653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5966156271380103880090073458474302814018483827208026597096849559979234858265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1193231254276020776018014691694860562803696765441605319419369911995846971653 + (3167039902096364288461884063033075340372392389006837581958995386837215 : Int) * 5) * (5966156271380103880090073458474302814018483827208026597096849559979234858265 : Int) = (1193247089475531257839457001115175728180398627403550353607279706972781157728 : Int) * 5 * 1193231254276020776018014691694860562803696765441605319419369911995846971653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH3)) = N3.frac (1193247089475531257839457001115175728180398627403550353607279706972781157728) (5966156271380103880090073458474302814018483827208026597096849559979234858265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5966156271380103880090073458474302814018483827208026597096849559979234858265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5966156271380103880090073458474302814018483827208026597096849559979234858265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1193247089475531257839457001115175728180398627403550353607279706972781157728 : Int) * 5966156271380103880090073458474302814018483827208026597096849559979234858265 = (1193247089475531257839457001115175728180398627403550353607279706972781157728 : Int) * 5966156271380103880090073458474302814018483827208026597096849559979234858265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH3)) = q11EdgeS004G019082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F03LogY ^ 2) 2 3 q11EdgeS004G019082F03LogH3 q11EdgeS004G019082F03LogH2 q11EdgeS004G019082F03LogH3_exact hBridge32
theorem q11EdgeS004G019082F03LogH1_exact : hsum (q11EdgeS004G019082F03LogY ^ 2) 1 5 = q11EdgeS004G019082F03LogH1 := by
  have hBridge1 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt2 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge6 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge8 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F03LogH1 = N3.frac (2383647363915733960713741338958528746329028335315417665164387563725624697229816501427102027159414307) (7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F03LogH2 = N3.frac (1193247089475531257839457001115175728180398627403550353607279706972781157728) (5966156271380103880090073458474302814018483827208026597096849559979234858265) := rfl
  have hInt19 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5966156271380103880090073458474302814018483827208026597096849559979234858265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22268167242959314609 : Int) * (1193247089475531257839457001115175728180398627403550353607279706972781157728 : Int) * (7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865 : Int) = (26571425750615567481448259370982050497137366348895172889406916096225223633801712876144403648352 : Int) * 1198571081983375107710641 * 5966156271380103880090073458474302814018483827208026597096849559979234858265 := rfl
  have hBridge23 : ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH2) = N3.frac (26571425750615567481448259370982050497137366348895172889406916096225223633801712876144403648352) (7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865 + (26571425750615567481448259370982050497137366348895172889406916096225223633801712876144403648352 : Int) * 3) * (7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865 : Int) = (2383647363915733960713741338958528746329028335315417665164387563725624697229816501427102027159414307 : Int) * 3 * 7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH2)) = N3.frac (2383647363915733960713741338958528746329028335315417665164387563725624697229816501427102027159414307) (7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2383647363915733960713741338958528746329028335315417665164387563725624697229816501427102027159414307 : Int) * 7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865 = (2383647363915733960713741338958528746329028335315417665164387563725624697229816501427102027159414307 : Int) * 7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH2)) = q11EdgeS004G019082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F03LogY ^ 2) 1 4 q11EdgeS004G019082F03LogH2 q11EdgeS004G019082F03LogH1 q11EdgeS004G019082F03LogH2_exact hBridge32
theorem q11EdgeS004G019082F03LogH0_exact : hsum (q11EdgeS004G019082F03LogY ^ 2) 0 6 = q11EdgeS004G019082F03LogH0 := by
  have hBridge1 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt2 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge6 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge8 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F03LogH0 = N3.frac (8570869936336516034327900218431437544747473537318987378295532838468009037844124414613856395526599650708562285309777965792428) (8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F03LogH1 = N3.frac (2383647363915733960713741338958528746329028335315417665164387563725624697229816501427102027159414307) (7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865) := rfl
  have hInt19 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22268167242959314609 : Int) * (2383647363915733960713741338958528746329028335315417665164387563725624697229816501427102027159414307 : Int) * (8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465 : Int) = (53079458147914667571261352856927652359029534001660467391804770480676010735259078202453804412391352306231072210588710963 : Int) * 1198571081983375107710641 * 7150862377469950035438779672097473292835593593847206309974494470428585416018548099142677648267297865 := rfl
  have hBridge23 : ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH1) = N3.frac (53079458147914667571261352856927652359029534001660467391804770480676010735259078202453804412391352306231072210588710963) (8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465 + (53079458147914667571261352856927652359029534001660467391804770480676010735259078202453804412391352306231072210588710963 : Int) * 1) * (8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465 : Int) = (8570869936336516034327900218431437544747473537318987378295532838468009037844124414613856395526599650708562285309777965792428 : Int) * 1 * 8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH1)) = N3.frac (8570869936336516034327900218431437544747473537318987378295532838468009037844124414613856395526599650708562285309777965792428) (8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8570869936336516034327900218431437544747473537318987378295532838468009037844124414613856395526599650708562285309777965792428 : Int) * 8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465 = (8570869936336516034327900218431437544747473537318987378295532838468009037844124414613856395526599650708562285309777965792428 : Int) * 8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082F03LogY ^ 2) * q11EdgeS004G019082F03LogH1)) = q11EdgeS004G019082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F03LogY ^ 2) 0 5 q11EdgeS004G019082F03LogH1 q11EdgeS004G019082F03LogH0 q11EdgeS004G019082F03LogH1_exact hBridge32
theorem q11EdgeS004G019082F03LogP0_exact : (q11EdgeS004G019082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082F03LogP0 := by
  have hBridge1 : q11EdgeS004G019082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082F03LogP1_exact : (q11EdgeS004G019082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082F03LogP1 := by
  have hBridge1 : q11EdgeS004G019082F03LogP1 = N3.frac (22268167242959314609) (1198571081983375107710641) := rfl
  have hBridge2 : q11EdgeS004G019082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt4 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge8 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge10 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (22268167242959314609 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1 * 1198571081983375107710641 := rfl
  have hBridge15 : (q11EdgeS004G019082F03LogP0 * (q11EdgeS004G019082F03LogY ^ 2)) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22268167242959314609 : Int) * 1198571081983375107710641 = (22268167242959314609 : Int) * 1198571081983375107710641 := rfl
  have hBridge19 : (q11EdgeS004G019082F03LogP0 * (q11EdgeS004G019082F03LogY ^ 2)) = q11EdgeS004G019082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F03LogY ^ 2) 0 q11EdgeS004G019082F03LogP0 q11EdgeS004G019082F03LogP1 q11EdgeS004G019082F03LogP0_exact hBridge19
theorem q11EdgeS004G019082F03LogP2_exact : (q11EdgeS004G019082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082F03LogP2 := by
  have hBridge1 : q11EdgeS004G019082F03LogP2 = N3.frac (495871272360406242866731961275040822881) (1436572638566798493721495439610756788332184630881) := rfl
  have hBridge2 : q11EdgeS004G019082F03LogP1 = N3.frac (22268167242959314609) (1198571081983375107710641) := rfl
  have hBridge3 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt4 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge8 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge10 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge9.trans hBridge8
  have hInt11 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1436572638566798493721495439610756788332184630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22268167242959314609 : Int) * (22268167242959314609 : Int) * (1436572638566798493721495439610756788332184630881 : Int) = (495871272360406242866731961275040822881 : Int) * 1198571081983375107710641 * 1198571081983375107710641 := rfl
  have hBridge15 : (q11EdgeS004G019082F03LogP1 * (q11EdgeS004G019082F03LogY ^ 2)) = N3.frac (495871272360406242866731961275040822881) (1436572638566798493721495439610756788332184630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1436572638566798493721495439610756788332184630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1436572638566798493721495439610756788332184630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (495871272360406242866731961275040822881 : Int) * 1436572638566798493721495439610756788332184630881 = (495871272360406242866731961275040822881 : Int) * 1436572638566798493721495439610756788332184630881 := rfl
  have hBridge19 : (q11EdgeS004G019082F03LogP1 * (q11EdgeS004G019082F03LogY ^ 2)) = q11EdgeS004G019082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F03LogY ^ 2) 1 q11EdgeS004G019082F03LogP1 q11EdgeS004G019082F03LogP2 q11EdgeS004G019082F03LogP1_exact hBridge19
theorem q11EdgeS004G019082F03LogP3_exact : (q11EdgeS004G019082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082F03LogP3 := by
  have hBridge1 : q11EdgeS004G019082F03LogP3 = N3.frac (11042144423900554870976012453616134614829777192663124768529) (1721834421754719734513729713845397637523371955904192380114530897540904721) := rfl
  have hBridge2 : q11EdgeS004G019082F03LogP2 = N3.frac (495871272360406242866731961275040822881) (1436572638566798493721495439610756788332184630881) := rfl
  have hBridge3 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt4 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge8 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge10 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge9.trans hBridge8
  have hInt11 : (1436572638566798493721495439610756788332184630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1721834421754719734513729713845397637523371955904192380114530897540904721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (495871272360406242866731961275040822881 : Int) * (22268167242959314609 : Int) * (1721834421754719734513729713845397637523371955904192380114530897540904721 : Int) = (11042144423900554870976012453616134614829777192663124768529 : Int) * 1436572638566798493721495439610756788332184630881 * 1198571081983375107710641 := rfl
  have hBridge15 : (q11EdgeS004G019082F03LogP2 * (q11EdgeS004G019082F03LogY ^ 2)) = N3.frac (11042144423900554870976012453616134614829777192663124768529) (1721834421754719734513729713845397637523371955904192380114530897540904721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1721834421754719734513729713845397637523371955904192380114530897540904721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1721834421754719734513729713845397637523371955904192380114530897540904721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11042144423900554870976012453616134614829777192663124768529 : Int) * 1721834421754719734513729713845397637523371955904192380114530897540904721 = (11042144423900554870976012453616134614829777192663124768529 : Int) * 1721834421754719734513729713845397637523371955904192380114530897540904721 := rfl
  have hBridge19 : (q11EdgeS004G019082F03LogP2 * (q11EdgeS004G019082F03LogY ^ 2)) = q11EdgeS004G019082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F03LogY ^ 2) 2 q11EdgeS004G019082F03LogP2 q11EdgeS004G019082F03LogP3 q11EdgeS004G019082F03LogP2_exact hBridge19
theorem q11EdgeS004G019082F03LogP4_exact : (q11EdgeS004G019082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082F03LogP4 := by
  have hBridge1 : q11EdgeS004G019082F03LogP4 = N3.frac (245888318752328188304027268138332252107934624701936511021053053533057613140161) (2063740945878773459001090814458145250457602768787072528131167235332925083988036969449546218836161) := rfl
  have hBridge2 : q11EdgeS004G019082F03LogP3 = N3.frac (11042144423900554870976012453616134614829777192663124768529) (1721834421754719734513729713845397637523371955904192380114530897540904721) := rfl
  have hBridge3 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt4 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge8 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge10 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge9.trans hBridge8
  have hInt11 : (1721834421754719734513729713845397637523371955904192380114530897540904721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2063740945878773459001090814458145250457602768787072528131167235332925083988036969449546218836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11042144423900554870976012453616134614829777192663124768529 : Int) * (22268167242959314609 : Int) * (2063740945878773459001090814458145250457602768787072528131167235332925083988036969449546218836161 : Int) = (245888318752328188304027268138332252107934624701936511021053053533057613140161 : Int) * 1721834421754719734513729713845397637523371955904192380114530897540904721 * 1198571081983375107710641 := rfl
  have hBridge15 : (q11EdgeS004G019082F03LogP3 * (q11EdgeS004G019082F03LogY ^ 2)) = N3.frac (245888318752328188304027268138332252107934624701936511021053053533057613140161) (2063740945878773459001090814458145250457602768787072528131167235332925083988036969449546218836161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2063740945878773459001090814458145250457602768787072528131167235332925083988036969449546218836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2063740945878773459001090814458145250457602768787072528131167235332925083988036969449546218836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245888318752328188304027268138332252107934624701936511021053053533057613140161 : Int) * 2063740945878773459001090814458145250457602768787072528131167235332925083988036969449546218836161 = (245888318752328188304027268138332252107934624701936511021053053533057613140161 : Int) * 2063740945878773459001090814458145250457602768787072528131167235332925083988036969449546218836161 := rfl
  have hBridge19 : (q11EdgeS004G019082F03LogP3 * (q11EdgeS004G019082F03LogY ^ 2)) = q11EdgeS004G019082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F03LogY ^ 2) 3 q11EdgeS004G019082F03LogP3 q11EdgeS004G019082F03LogP4 q11EdgeS004G019082F03LogP3_exact hBridge19
theorem q11EdgeS004G019082F03LogP5_exact : (q11EdgeS004G019082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082F03LogP5 := by
  have hBridge1 : q11EdgeS004G019082F03LogP5 = N3.frac (5475482205066933130386504632835316872761457620408239358976285544641891605844763167529988811912049) (2473540218435315474649445586458464824558474605421352299517501019826126511351627461915051642632665875716091213344175289201) := rfl
  have hBridge2 : q11EdgeS004G019082F03LogP4 = N3.frac (245888318752328188304027268138332252107934624701936511021053053533057613140161) (2063740945878773459001090814458145250457602768787072528131167235332925083988036969449546218836161) := rfl
  have hBridge3 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt4 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge8 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge10 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge9.trans hBridge8
  have hInt11 : (2063740945878773459001090814458145250457602768787072528131167235332925083988036969449546218836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2473540218435315474649445586458464824558474605421352299517501019826126511351627461915051642632665875716091213344175289201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245888318752328188304027268138332252107934624701936511021053053533057613140161 : Int) * (22268167242959314609 : Int) * (2473540218435315474649445586458464824558474605421352299517501019826126511351627461915051642632665875716091213344175289201 : Int) = (5475482205066933130386504632835316872761457620408239358976285544641891605844763167529988811912049 : Int) * 2063740945878773459001090814458145250457602768787072528131167235332925083988036969449546218836161 * 1198571081983375107710641 := rfl
  have hBridge15 : (q11EdgeS004G019082F03LogP4 * (q11EdgeS004G019082F03LogY ^ 2)) = N3.frac (5475482205066933130386504632835316872761457620408239358976285544641891605844763167529988811912049) (2473540218435315474649445586458464824558474605421352299517501019826126511351627461915051642632665875716091213344175289201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2473540218435315474649445586458464824558474605421352299517501019826126511351627461915051642632665875716091213344175289201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2473540218435315474649445586458464824558474605421352299517501019826126511351627461915051642632665875716091213344175289201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5475482205066933130386504632835316872761457620408239358976285544641891605844763167529988811912049 : Int) * 2473540218435315474649445586458464824558474605421352299517501019826126511351627461915051642632665875716091213344175289201 = (5475482205066933130386504632835316872761457620408239358976285544641891605844763167529988811912049 : Int) * 2473540218435315474649445586458464824558474605421352299517501019826126511351627461915051642632665875716091213344175289201 := rfl
  have hBridge19 : (q11EdgeS004G019082F03LogP4 * (q11EdgeS004G019082F03LogY ^ 2)) = q11EdgeS004G019082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F03LogY ^ 2) 4 q11EdgeS004G019082F03LogP4 q11EdgeS004G019082F03LogP5 q11EdgeS004G019082F03LogP4_exact hBridge19
theorem q11EdgeS004G019082F03LogP6_exact : (q11EdgeS004G019082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082F03LogP6 := by
  have hBridge1 : q11EdgeS004G019082F03LogP6 = N3.frac (121928953478278116822117520038590516477441673230130286827842800981067445285717619195320806006803021639772639828823841) (2964713775939410075757044914443446511666153514443274780366591025445556717979021619863011517619344249716044876272210010559977175067907391200087841) := rfl
  have hBridge2 : q11EdgeS004G019082F03LogP5 = N3.frac (5475482205066933130386504632835316872761457620408239358976285544641891605844763167529988811912049) (2473540218435315474649445586458464824558474605421352299517501019826126511351627461915051642632665875716091213344175289201) := rfl
  have hBridge3 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hInt4 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge8 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge10 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge9.trans hBridge8
  have hInt11 : (2473540218435315474649445586458464824558474605421352299517501019826126511351627461915051642632665875716091213344175289201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2964713775939410075757044914443446511666153514443274780366591025445556717979021619863011517619344249716044876272210010559977175067907391200087841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5475482205066933130386504632835316872761457620408239358976285544641891605844763167529988811912049 : Int) * (22268167242959314609 : Int) * (2964713775939410075757044914443446511666153514443274780366591025445556717979021619863011517619344249716044876272210010559977175067907391200087841 : Int) = (121928953478278116822117520038590516477441673230130286827842800981067445285717619195320806006803021639772639828823841 : Int) * 2473540218435315474649445586458464824558474605421352299517501019826126511351627461915051642632665875716091213344175289201 * 1198571081983375107710641 := rfl
  have hBridge15 : (q11EdgeS004G019082F03LogP5 * (q11EdgeS004G019082F03LogY ^ 2)) = N3.frac (121928953478278116822117520038590516477441673230130286827842800981067445285717619195320806006803021639772639828823841) (2964713775939410075757044914443446511666153514443274780366591025445556717979021619863011517619344249716044876272210010559977175067907391200087841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2964713775939410075757044914443446511666153514443274780366591025445556717979021619863011517619344249716044876272210010559977175067907391200087841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2964713775939410075757044914443446511666153514443274780366591025445556717979021619863011517619344249716044876272210010559977175067907391200087841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121928953478278116822117520038590516477441673230130286827842800981067445285717619195320806006803021639772639828823841 : Int) * 2964713775939410075757044914443446511666153514443274780366591025445556717979021619863011517619344249716044876272210010559977175067907391200087841 = (121928953478278116822117520038590516477441673230130286827842800981067445285717619195320806006803021639772639828823841 : Int) * 2964713775939410075757044914443446511666153514443274780366591025445556717979021619863011517619344249716044876272210010559977175067907391200087841 := rfl
  have hBridge19 : (q11EdgeS004G019082F03LogP5 * (q11EdgeS004G019082F03LogY ^ 2)) = q11EdgeS004G019082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F03LogY ^ 2) 5 q11EdgeS004G019082F03LogP5 q11EdgeS004G019082F03LogP6 q11EdgeS004G019082F03LogP5_exact hBridge19
def q11EdgeS004G019082F03LogPositive : QI := ⟨((3801138353281 : Rat) / 1099511627776), ((3801138353283 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G019082F03LogPositive_exact : logPos q11EdgeS004G019082F03LogArgument q11EdgeS004G019082F03LogK = q11EdgeS004G019082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082F03LogArgument q11EdgeS004G019082F03LogK q11EdgeS004G019082F03LogDown q11EdgeS004G019082F03LogUp q11EdgeS004G019082F03LogY q11EdgeS004G019082F03LogH0 q11EdgeS004G019082F03LogP6 q11EdgeS004G019082F03LogPositive
    q11EdgeS004G019082F03LogDown_exact q11EdgeS004G019082F03LogUp_exact q11EdgeS004G019082F03LogY_exact q11EdgeS004G019082F03LogH0_exact q11EdgeS004G019082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F03LogDown = N3.frac (545036897991) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G019082F03LogUp = N3.frac (1090073795983) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G019082F03LogY = N3.frac (-4718915897) (1094792711879) := rfl
  have hBridge7 : q11EdgeS004G019082F03LogH0 = N3.frac (8570869936336516034327900218431437544747473537318987378295532838468009037844124414613856395526599650708562285309777965792428) (8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465) := rfl
  have hBridge8 : q11EdgeS004G019082F03LogP6 = N3.frac (121928953478278116822117520038590516477441673230130286827842800981067445285717619195320806006803021639772639828823841) (2964713775939410075757044914443446511666153514443274780366591025445556717979021619863011517619344249716044876272210010559977175067907391200087841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (545036897991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545036897990 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1094792711879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1094792711878 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4718915897 : Int) * 1 < (0 : Int) * 1094792711879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4718915896 rfl
  have hBridge16 : q11EdgeS004G019082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G019082F03LogY) = N3.frac (4718915897) (1094792711879) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4718915897) (1094792711879))
  have hInt18 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4718915897 : Int) * (8570869936336516034327900218431437544747473537318987378295532838468009037844124414613856395526599650708562285309777965792428 : Int) * (9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735 : Int) = (-40445214393697763455985326051385883034471501725841392299381142675532220974622313308167146061325590778083281882162960812318210691427916 : Int) * 1094792711879 * 8570816856878368119660328957078580617095114507784985717828141033697528361833389155535653941722187259356256054237567377081465 := rfl
  have hBridge22 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogH0) = N3.frac (-40445214393697763455985326051385883034471501725841392299381142675532220974622313308167146061325590778083281882162960812318210691427916) (9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-40445214393697763455985326051385883034471501725841392299381142675532220974622313308167146061325590778083281882162960812318210691427916 : Int) * (9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735 : Int) = (-80890428787395526911970652102771766068943003451682784598762285351064441949244626616334292122651181556166563764325921624636421382855832 : Int) * 1 * 9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogH0)) = N3.frac (-80890428787395526911970652102771766068943003451682784598762285351064441949244626616334292122651181556166563764325921624636421382855832) (9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2964713775939410075757044914443446511666153514443274780366591025445556717979021619863011517619344249716044876272210010559977175067907391200087841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3245747034705736737629512035822746342486270816774079391711108294518044533547159875440997831858293281176293345792115817665568638872935878793572307751404163239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4718915897 : Int) * (121928953478278116822117520038590516477441673230130286827842800981067445285717619195320806006803021639772639828823841 : Int) * (3245747034705736737629512035822746342486270816774079391711108294518044533547159875440997831858293281176293345792115817665568638872935878793572307751404163239 : Int) = (575372476873220049659113486512320841678839953695941149893077095766566363587950580273791699480355868963558117553892182107500377 : Int) * 1094792711879 * 2964713775939410075757044914443446511666153514443274780366591025445556717979021619863011517619344249716044876272210010559977175067907391200087841 := rfl
  have hBridge32 : ((-q11EdgeS004G019082F03LogY) * q11EdgeS004G019082F03LogP6) = N3.frac (575372476873220049659113486512320841678839953695941149893077095766566363587950580273791699480355868963558117553892182107500377) (3245747034705736737629512035822746342486270816774079391711108294518044533547159875440997831858293281176293345792115817665568638872935878793572307751404163239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1094792711879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4718915897 : Int) * (-4718915897 : Int) * (1198571081983375107710641 : Int) = (22268167242959314609 : Int) * 1094792711879 * 1094792711879 := rfl
  have hBridge37 : (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) = N3.frac (22268167242959314609) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G019082F03LogY ^ 2) = (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogY) := pow_two q11EdgeS004G019082F03LogY
  have hBridge39 : (q11EdgeS004G019082F03LogY ^ 2) = N3.frac (22268167242959314609) (1198571081983375107710641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1198571081983375107710641 - (22268167242959314609 : Int) * 1) * (1198571081983375107710641 : Int) = (1198548813816132148396032 : Int) * 1 * 1198571081983375107710641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G019082F03LogY ^ 2)) = N3.frac (1198548813816132148396032) (1198571081983375107710641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3245747034705736737629512035822746342486270816774079391711108294518044533547159875440997831858293281176293345792115817665568638872935878793572307751404163239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1198571081983375107710641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3245686732201460091699958191521876477964740268102525377269891734848062140942617344288194555864719825953842957870578524444630923892911948366227760128068681728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1198548813816132148396032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (575372476873220049659113486512320841678839953695941149893077095766566363587950580273791699480355868963558117553892182107500377 : Int) * 1198571081983375107710641 * (3245686732201460091699958191521876477964740268102525377269891734848062140942617344288194555864719825953842957870578524444630923892911948366227760128068681728 : Int) = (575372476873220049659113486512320841678839953695941149893077095766566363587950580273791699480355868963558117553892182107500377 : Int) * 3245747034705736737629512035822746342486270816774079391711108294518044533547159875440997831858293281176293345792115817665568638872935878793572307751404163239 * (1198548813816132148396032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G019082F03LogY) * q11EdgeS004G019082F03LogP6) / ((1 : Rat) - (q11EdgeS004G019082F03LogY ^ 2))) = N3.frac (575372476873220049659113486512320841678839953695941149893077095766566363587950580273791699480355868963558117553892182107500377) (3245686732201460091699958191521876477964740268102525377269891734848062140942617344288194555864719825953842957870578524444630923892911948366227760128068681728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3245686732201460091699958191521876477964740268102525377269891734848062140942617344288194555864719825953842957870578524444630923892911948366227760128068681728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1622843366100730045849979095760938238982370134051262688634945867424031070471308672144097277932359912976921478935289262222315461946455974183113880064034340864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (575372476873220049659113486512320841678839953695941149893077095766566363587950580273791699480355868963558117553892182107500377 : Int) * (1622843366100730045849979095760938238982370134051262688634945867424031070471308672144097277932359912976921478935289262222315461946455974183113880064034340864 : Int) = (575372476873220049659113486512320841678839953695941149893077095766566363587950580273791699480355868963558117553892182107500377 : Int) * 1 * 3245686732201460091699958191521876477964740268102525377269891734848062140942617344288194555864719825953842957870578524444630923892911948366227760128068681728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G019082F03LogY) * q11EdgeS004G019082F03LogP6) / ((1 : Rat) - (q11EdgeS004G019082F03LogY ^ 2)))) = N3.frac (575372476873220049659113486512320841678839953695941149893077095766566363587950580273791699480355868963558117553892182107500377) (1622843366100730045849979095760938238982370134051262688634945867424031070471308672144097277932359912976921478935289262222315461946455974183113880064034340864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G019082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G019082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G019082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G019082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1090073795983 : Int) * 549755813888 - (545036897991 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G019082F03LogUp - q11EdgeS004G019082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1090073795982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (545036897991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1090073795982 : Int) = (1 : Int) * 1099511627776 * (545036897991 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G019082F03LogUp - q11EdgeS004G019082F03LogDown) / q11EdgeS004G019082F03LogDown) = N3.frac (1) (1090073795982) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1622843366100730045849979095760938238982370134051262688634945867424031070471308672144097277932359912976921478935289262222315461946455974183113880064034340864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-80890428787395526911970652102771766068943003451682784598762285351064441949244626616334292122651181556166563764325921624636421382855832 : Int) * 1622843366100730045849979095760938238982370134051262688634945867424031070471308672144097277932359912976921478935289262222315461946455974183113880064034340864 - (575372476873220049659113486512320841678839953695941149893077095766566363587950580273791699480355868963558117553892182107500377 : Int) * 9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735) * (1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920 : Int) = (-16158521245368536262130887595064771004029021230828639725220087093617659116509601355500962280058542441849052664568169108424652890869138240574526766597879078539 : Int) * 9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735 * 1622843366100730045849979095760938238982370134051262688634945867424031070471308672144097277932359912976921478935289262222315461946455974183113880064034340864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F03LogY) * q11EdgeS004G019082F03LogP6) / ((1 : Rat) - (q11EdgeS004G019082F03LogY ^ 2))))) = N3.frac (-16158521245368536262130887595064771004029021230828639725220087093617659116509601355500962280058542441849052664568169108424652890869138240574526766597879078539) (1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G019082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (35751039273192276057371632682874368019573927017769020183055161988730542877089720083740851516950143804327856219678098637900817080462582591657572392920678400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-16158521245368536262130887595064771004029021230828639725220087093617659116509601355500962280058542441849052664568169108424652890869138240574526766597879078539 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920) * (35751039273192276057371632682874368019573927017769020183055161988730542877089720083740851516950143804327856219678098637900817080462582591657572392920678400000000000000000000 : Int) = (123595461037449258348905369306324471896132869292018356119027420313910802988308222258999177390855545223740914175119083591217066137109766146126287269449340156035656245528133089 : Int) * 1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F03LogY) * q11EdgeS004G019082F03LogP6) / ((1 : Rat) - (q11EdgeS004G019082F03LogY ^ 2))))) + ((q11EdgeS004G019082F03LogK : Rat) * L2.lo)) = N3.frac (123595461037449258348905369306324471896132869292018356119027420313910802988308222258999177390855545223740914175119083591217066137109766146126287269449340156035656245528133089) (35751039273192276057371632682874368019573927017769020183055161988730542877089720083740851516950143804327856219678098637900817080462582591657572392920678400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1622843366100730045849979095760938238982370134051262688634945867424031070471308672144097277932359912976921478935289262222315461946455974183113880064034340864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-80890428787395526911970652102771766068943003451682784598762285351064441949244626616334292122651181556166563764325921624636421382855832 : Int) * 1622843366100730045849979095760938238982370134051262688634945867424031070471308672144097277932359912976921478935289262222315461946455974183113880064034340864 + (575372476873220049659113486512320841678839953695941149893077095766566363587950580273791699480355868963558117553892182107500377 : Int) * 9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735) * (1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920 : Int) = (-16158521245368536262130887593735660582451882916116087571376625949339538823471977299247954188837774141960886824135710282625030833563318989025035825929553207669 : Int) * 9383267829760115648174989515253291067093685719259960771460354000342995397871092473958428303731709213294098281403058498474998059656222735 * 1622843366100730045849979095760938238982370134051262688634945867424031070471308672144097277932359912976921478935289262222315461946455974183113880064034340864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F03LogY) * q11EdgeS004G019082F03LogP6) / ((1 : Rat) - (q11EdgeS004G019082F03LogY ^ 2))))) = N3.frac (-16158521245368536262130887593735660582451882916116087571376625949339538823471977299247954188837774141960886824135710282625030833563318989025035825929553207669) (1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1090073795982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16158521245368536262130887593735660582451882916116087571376625949339538823471977299247954188837774141960886824135710282625030833563318989025035825929553207669 : Int) * 1090073795982 + (1 : Int) * 1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920) * (1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920 : Int) = (-16158521243649034247904600991747845241517236375762537835597478479017825731544257277209133913661531742895779802086428552558430673762786400656526656874975093109 : Int) * 1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920 * 1090073795982 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F03LogY) * q11EdgeS004G019082F03LogP6) / ((1 : Rat) - (q11EdgeS004G019082F03LogY ^ 2))))) + ((q11EdgeS004G019082F03LogUp - q11EdgeS004G019082F03LogDown) / q11EdgeS004G019082F03LogDown)) = N3.frac (-16158521243649034247904600991747845241517236375762537835597478479017825731544257277209133913661531742895779802086428552558430673762786400656526656874975093109) (1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G019082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (35751039273192276057371632682874368019573927017769020183055161988730542877089720083740851516950143804327856219678098637900817080462582591657572392920678400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16158521243649034247904600991747845241517236375762537835597478479017825731544257277209133913661531742895779802086428552558430673762786400656526656874975093109 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920) * (35751039273192276057371632682874368019573927017769020183055161988730542877089720083740851516950143804327856219678098637900817080462582591657572392920678400000000000000000000 : Int) = (123595461037482055247243652979468786505227401574525022688160145002226115858559537499147065723191376260891973032894602371988473145432627766633563268565545128042215286691955231 : Int) * 1874384087846343202956725855603883666024637504829208405373362476874755886394361516326432356011875699488344308170259097866774358548156650181496531473959663697920 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F03LogY) * q11EdgeS004G019082F03LogP6) / ((1 : Rat) - (q11EdgeS004G019082F03LogY ^ 2))))) + ((q11EdgeS004G019082F03LogUp - q11EdgeS004G019082F03LogDown) / q11EdgeS004G019082F03LogDown)) + ((q11EdgeS004G019082F03LogK : Rat) * L2.hi)) = N3.frac (123595461037482055247243652979468786505227401574525022688160145002226115858559537499147065723191376260891973032894602371988473145432627766633563268565545128042215286691955231) (35751039273192276057371632682874368019573927017769020183055161988730542877089720083740851516950143804327856219678098637900817080462582591657572392920678400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (35751039273192276057371632682874368019573927017769020183055161988730542877089720083740851516950143804327856219678098637900817080462582591657572392920678400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3801138353281 : Int) * 35751039273192276057371632682874368019573927017769020183055161988730542877089720083740851516950143804327856219678098637900817080462582591657572392920678400000000000000000000 ≤ (123595461037449258348905369306324471896132869292018356119027420313910802988308222258999177390855545223740914175119083591217066137109766146126287269449340156035656245528133089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24572441402929816559772722413810195279538815868337293896275058696035971593047640175956626472422592871354273649087233530668105124290418635076114702500399217018333488757080064 rfl
  have hInt115 : (123595461037449258348905369306324471896132869292018356119027420313910802988308222258999177390855545223740914175119083591217066137109766146126287269449340156035656245528133089 : Int) * 1099511627776 < ((3801138353281 : Int)+1) * 35751039273192276057371632682874368019573927017769020183055161988730542877089720083740851516950143804327856219678098637900817080462582591657572392920678400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11178597870262459497598910269064172740035111149431726286780103292694571284042079907784225044527550932973582570590865107232711956172163956581457690420279182981666511242919935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F03LogY) * q11EdgeS004G019082F03LogP6) / ((1 : Rat) - (q11EdgeS004G019082F03LogY ^ 2))))) + ((q11EdgeS004G019082F03LogK : Rat) * L2.lo))) = N3.frac (3801138353281) 1099511627776 := root129_rdn_cert (3801138353281 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35751039273192276057371632682874368019573927017769020183055161988730542877089720083740851516950143804327856219678098637900817080462582591657572392920678400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3801138353283 : Int)-1) * 35751039273192276057371632682874368019573927017769020183055161988730542877089720083740851516950143804327856219678098637900817080462582591657572392920678400000000000000000000 < (123595461037482055247243652979468786505227401574525022688160145002226115858559537499147065723191376260891973032894602371988473145432627766633563268565545128042215286691955231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24881973207667811459350781736322150660250537849371632352851797824051734615878967347863414903135503381770346478237743571651248162180052683373808460175965115702206320928096255 rfl
  have hInt119 : (123595461037482055247243652979468786505227401574525022688160145002226115858559537499147065723191376260891973032894602371988473145432627766633563268565545128042215286691955231 : Int) * 1099511627776 ≤ (3801138353283 : Int) * 35751039273192276057371632682874368019573927017769020183055161988730542877089720083740851516950143804327856219678098637900817080462582591657572392920678400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10869066065524464598020850946552217359323389168397387830203364164678808261210752735877436613814640422557509741440355066249568918282529908283763932744713284297793679071903744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F03LogY) * q11EdgeS004G019082F03LogP6) / ((1 : Rat) - (q11EdgeS004G019082F03LogY ^ 2))))) + ((q11EdgeS004G019082F03LogUp - q11EdgeS004G019082F03LogDown) / q11EdgeS004G019082F03LogDown)) + ((q11EdgeS004G019082F03LogK : Rat) * L2.hi))) = N3.frac (3801138353283) 1099511627776 := root129_rup_cert (3801138353283 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G019082F03LogPositive.lo = N3.frac (3801138353281) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G019082F03LogPositive.hi = N3.frac (3801138353283) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3801138353281 : Int) * 1099511627776 = (3801138353281 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F03LogY) * q11EdgeS004G019082F03LogP6) / ((1 : Rat) - (q11EdgeS004G019082F03LogY ^ 2))))) + ((q11EdgeS004G019082F03LogK : Rat) * L2.lo))) = q11EdgeS004G019082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3801138353283 : Int) * 1099511627776 = (3801138353283 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G019082F03LogY * q11EdgeS004G019082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F03LogY) * q11EdgeS004G019082F03LogP6) / ((1 : Rat) - (q11EdgeS004G019082F03LogY ^ 2))))) + ((q11EdgeS004G019082F03LogUp - q11EdgeS004G019082F03LogDown) / q11EdgeS004G019082F03LogDown)) + ((q11EdgeS004G019082F03LogK : Rat) * L2.hi))) = q11EdgeS004G019082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G019082F03LogValue : QI := ⟨((3801138353281 : Rat) / 1099511627776), ((3801138353283 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G019082F03LogValue_exact : logI q11EdgeS004G019082F03LogArgument = q11EdgeS004G019082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082F03LogArgument q11EdgeS004G019082F03LogK q11EdgeS004G019082F03LogPositive q11EdgeS004G019082F03LogValue q11EdgeS004G019082F03LogK_exact q11EdgeS004G019082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F03LogArgument = N3.frac (1666887956715355891085318635372257233071801) (52541244723610238664621815283570025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt7 : (0 : Int) * 52541244723610238664621815283570025000000 < (1666887956715355891085318635372257233071801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1666887956715355891085318635372257233071800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082F03LogPositive.lo = N3.frac (3801138353281) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G019082F03LogPositive.hi = N3.frac (3801138353283) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G019082F03LogValue.lo = N3.frac (3801138353281) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G019082F03LogValue.hi = N3.frac (3801138353283) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3801138353281 : Int) * 1099511627776 = (3801138353281 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G019082F03LogPositive.lo = q11EdgeS004G019082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3801138353283 : Int) * 1099511627776 = (3801138353283 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G019082F03LogPositive.hi = q11EdgeS004G019082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082F03AtanMagnitude : Rat := ((1279157037231492275349 : Rat) / 175057792790000000000)
def q11EdgeS004G019082F03AtanReduced : Rat := ((175057792790000000000 : Rat) / 1279157037231492275349)
def q11EdgeS004G019082F03AtanRatio : Rat := ((-578925866071492275349 : Rat) / 5291685941715969101396)
def q11EdgeS004G019082F03AtanDown : Rat := ((-120289776903 : Rat) / 1099511627776)
def q11EdgeS004G019082F03AtanUp : Rat := ((-60144888451 : Rat) / 549755813888)
def q11EdgeS004G019082F03AtanIndex : Nat := 1
theorem q11EdgeS004G019082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082F03AtanArgument = q11EdgeS004G019082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082F03AtanArgument = N3.frac (1279157037231492275349) (175057792790000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (0 : Int) * 175057792790000000000 ≤ (1279157037231492275349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1279157037231492275349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082F03AtanMagnitude = N3.frac (1279157037231492275349) (175057792790000000000) := rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1279157037231492275349 : Int) * 175057792790000000000 = (1279157037231492275349 : Int) * 175057792790000000000 := rfl
  have hBridge11 : q11EdgeS004G019082F03AtanArgument = q11EdgeS004G019082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082F03AtanMagnitude = q11EdgeS004G019082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G019082F03AtanMagnitude = N3.frac (1279157037231492275349) (175057792790000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (1 : Int) * 175057792790000000000 < (1279157037231492275349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1104099244441492275348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1279157037231492275349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1279157037231492275349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175057792790000000000 * (1279157037231492275349 : Int) = (175057792790000000000 : Int) * 1 * (1279157037231492275349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082F03AtanMagnitude) = N3.frac (175057792790000000000) (1279157037231492275349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082F03AtanReduced = N3.frac (175057792790000000000) (1279157037231492275349) := rfl
  have hInt14 : (1279157037231492275349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1279157037231492275349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175057792790000000000 : Int) * 1279157037231492275349 = (175057792790000000000 : Int) * 1279157037231492275349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082F03AtanMagnitude) = q11EdgeS004G019082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082F03AtanIndex_exact : atIdx q11EdgeS004G019082F03AtanReduced = q11EdgeS004G019082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G019082F03AtanReduced = N3.frac (175057792790000000000) (1279157037231492275349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1279157037231492275349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1279157037231492275348 rfl
  have hInt12 : (1 : Int) * 1279157037231492275349 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121305305088507724651 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1279157037231492275349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1279157037231492275348 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (175057792790000000000 : Int) * 8 < (3 : Int) * 1279157037231492275349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2437008769374476826046 rfl
  have hBridge25 : q11EdgeS004G019082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G019082F03AtanIndex]
theorem q11EdgeS004G019082F03AtanRatio_exact : (q11EdgeS004G019082F03AtanReduced - (q11EdgeS004G019082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082F03AtanReduced * ((q11EdgeS004G019082F03AtanIndex : Rat) / 4)) = q11EdgeS004G019082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G019082F03AtanReduced = N3.frac (175057792790000000000) (1279157037231492275349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G019082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G019082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G019082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1279157037231492275349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5116628148925969101396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175057792790000000000 : Int) * 4 - (1 : Int) * 1279157037231492275349) * (5116628148925969101396 : Int) = (-578925866071492275349 : Int) * 1279157037231492275349 * 4 := rfl
  have hBridge16 : (q11EdgeS004G019082F03AtanReduced - ((q11EdgeS004G019082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-578925866071492275349) (5116628148925969101396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1279157037231492275349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1279157037231492275349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175057792790000000000 : Int) * (1 : Int) * (1279157037231492275349 : Int) = (43764448197500000000 : Int) * 1279157037231492275349 * 4 := rfl
  have hBridge22 : (q11EdgeS004G019082F03AtanReduced * ((q11EdgeS004G019082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (43764448197500000000) (1279157037231492275349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1279157037231492275349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1279157037231492275349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1279157037231492275349 + (43764448197500000000 : Int) * 1) * (1279157037231492275349 : Int) = (1322921485428992275349 : Int) * 1 * 1279157037231492275349 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082F03AtanReduced * ((q11EdgeS004G019082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1322921485428992275349) (1279157037231492275349) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5116628148925969101396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1279157037231492275349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5291685941715969101396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1322921485428992275349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-578925866071492275349 : Int) * 1279157037231492275349 * (5291685941715969101396 : Int) = (-578925866071492275349 : Int) * 5116628148925969101396 * (1322921485428992275349 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082F03AtanReduced - ((q11EdgeS004G019082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082F03AtanReduced * ((q11EdgeS004G019082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-578925866071492275349) (5291685941715969101396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082F03AtanRatio = N3.frac (-578925866071492275349) (5291685941715969101396) := rfl
  have hInt35 : (5291685941715969101396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5291685941715969101396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-578925866071492275349 : Int) * 5291685941715969101396 = (-578925866071492275349 : Int) * 5291685941715969101396 := rfl
  have hBridge38 : ((q11EdgeS004G019082F03AtanReduced - ((q11EdgeS004G019082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082F03AtanReduced * ((q11EdgeS004G019082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082F03AtanDown_exact : rdn q11EdgeS004G019082F03AtanRatio = q11EdgeS004G019082F03AtanDown := by
  have hBridge1 : q11EdgeS004G019082F03AtanRatio = N3.frac (-578925866071492275349) (5291685941715969101396) := rfl
  have hInt2 : 0 < (5291685941715969101396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-120289776903 : Int) * 5291685941715969101396 ≤ (-578925866071492275349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3858342140977237362764 rfl
  have hInt4 : (-578925866071492275349 : Int) * 1099511627776 < ((-120289776903 : Int)+1) * 5291685941715969101396 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1433343800738731738631 rfl
  have hBridge5 : (rdn q11EdgeS004G019082F03AtanRatio) = N3.frac (-120289776903) 1099511627776 := root129_rdn_cert (-120289776903 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120289776903 : Int) * 1099511627776 = (-120289776903 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082F03AtanRatio) = q11EdgeS004G019082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082F03AtanUp_exact : rup q11EdgeS004G019082F03AtanRatio = q11EdgeS004G019082F03AtanUp := by
  have hBridge1 : q11EdgeS004G019082F03AtanRatio = N3.frac (-578925866071492275349) (5291685941715969101396) := rfl
  have hInt2 : 0 < (5291685941715969101396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-120289776902 : Int)-1) * 5291685941715969101396 < (-578925866071492275349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3858342140977237362763 rfl
  have hInt4 : (-578925866071492275349 : Int) * 1099511627776 ≤ (-120289776902 : Int) * 5291685941715969101396 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1433343800738731738632 rfl
  have hBridge5 : (rup q11EdgeS004G019082F03AtanRatio) = N3.frac (-120289776902) 1099511627776 := root129_rup_cert (-120289776902 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082F03AtanUp = N3.frac (-60144888451) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120289776902 : Int) * 549755813888 = (-60144888451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082F03AtanRatio) = q11EdgeS004G019082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082F03AtanH0 : Rat := ((990228055004268594285197840519827163742759951097261546723054917053259715526864847891141438942477329591868601952648407152397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G019082F03AtanH1 : Rat := ((816499373420290167126525203439180207273464138502210699003289723435327965193882512492289590446132521 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G019082F03AtanH2 : Rat := ((134894839197887136706196989125148073838778813076215662323374431181699142957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G019082F03AtanH3 : Rat := ((15928323751356991721961166070577446591502896534951 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G019082F03AtanH4 : Rat := ((13167957341914559311325255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G019082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082F03AtanP1 : Rat := ((14469630427373512271409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G019082F03AtanP2 : Rat := ((209370204704773371383614608540179110478845281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G019082F03AtanP3 : Rat := ((3029509484581609667436368229184742322535010886977611641549790870929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G019082F03AtanP4 : Rat := ((43835882618118705577415810706301247913563757492163933479679822924646231665852623135968961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G019082F03AtanP5 : Rat := ((634289020941904083806742238085380393787552171110270887110418144321016433729763536063265671383332978271231736049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G019082F03AtanP6 : Rat := ((9177927717169930263307396838918367758553457367106469484366675198214154346736325179154161455676312089910548658561707770734868337323041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G019082F03AtanH6_exact : hsum (-q11EdgeS004G019082F03AtanDown ^ 2) 6 0 = q11EdgeS004G019082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120289776903 : Int) * (-120289776903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03AtanDown ^ 2) = (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) := pow_two q11EdgeS004G019082F03AtanDown
  have hBridge8 : (q11EdgeS004G019082F03AtanDown ^ 2) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F03AtanDown ^ 2)) = N3.frac (-14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082F03AtanH5_exact : hsum (-q11EdgeS004G019082F03AtanDown ^ 2) 5 1 = q11EdgeS004G019082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120289776903 : Int) * (-120289776903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03AtanDown ^ 2) = (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) := pow_two q11EdgeS004G019082F03AtanDown
  have hBridge8 : (q11EdgeS004G019082F03AtanDown ^ 2) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F03AtanDown ^ 2)) = N3.frac (-14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14469630427373512271409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH6)) = q11EdgeS004G019082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F03AtanDown ^ 2) 5 0 q11EdgeS004G019082F03AtanH6 q11EdgeS004G019082F03AtanH5 q11EdgeS004G019082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e328d24a0c65356d : q11EdgeS004G019082F03AtanH4 = N3.frac (13167957341914559311325255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanH4_exact : hsum (-q11EdgeS004G019082F03AtanDown ^ 2) 4 2 = q11EdgeS004G019082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120289776903 : Int) * (-120289776903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03AtanDown ^ 2) = (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) := pow_two q11EdgeS004G019082F03AtanDown
  have hBridge8 : (q11EdgeS004G019082F03AtanDown ^ 2) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F03AtanDown ^ 2)) = N3.frac (-14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F03AtanH4 = N3.frac (13167957341914559311325255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e328d24a0c65356d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14469630427373512271409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14469630427373512271409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH5) = N3.frac (-14469630427373512271409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14469630427373512271409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13167957341914559311325255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH5)) = N3.frac (13167957341914559311325255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13167957341914559311325255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13167957341914559311325255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH5)) = q11EdgeS004G019082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F03AtanDown ^ 2) 4 1 q11EdgeS004G019082F03AtanH5 q11EdgeS004G019082F03AtanH4 q11EdgeS004G019082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ef0e8fd2ffd67741 : q11EdgeS004G019082F03AtanH3 = N3.frac (15928323751356991721961166070577446591502896534951) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanH3_exact : hsum (-q11EdgeS004G019082F03AtanDown ^ 2) 3 3 = q11EdgeS004G019082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120289776903 : Int) * (-120289776903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03AtanDown ^ 2) = (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) := pow_two q11EdgeS004G019082F03AtanDown
  have hBridge8 : (q11EdgeS004G019082F03AtanDown ^ 2) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F03AtanDown ^ 2)) = N3.frac (-14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F03AtanH3 = N3.frac (15928323751356991721961166070577446591502896534951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef0e8fd2ffd67741
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F03AtanH4 = N3.frac (13167957341914559311325255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e328d24a0c65356d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14469630427373512271409 : Int) * (13167957341914559311325255 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-21170608468991482611338155614523803530337348255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH4) = N3.frac (-21170608468991482611338155614523803530337348255) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-21170608468991482611338155614523803530337348255 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15928323751356991721961166070577446591502896534951 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH4)) = N3.frac (15928323751356991721961166070577446591502896534951) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15928323751356991721961166070577446591502896534951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15928323751356991721961166070577446591502896534951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH4)) = q11EdgeS004G019082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F03AtanDown ^ 2) 3 2 q11EdgeS004G019082F03AtanH4 q11EdgeS004G019082F03AtanH3 q11EdgeS004G019082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ab58928c6dfaa5fa : q11EdgeS004G019082F03AtanH2 = N3.frac (134894839197887136706196989125148073838778813076215662323374431181699142957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanH2_exact : hsum (-q11EdgeS004G019082F03AtanDown ^ 2) 2 4 = q11EdgeS004G019082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120289776903 : Int) * (-120289776903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03AtanDown ^ 2) = (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) := pow_two q11EdgeS004G019082F03AtanDown
  have hBridge8 : (q11EdgeS004G019082F03AtanDown ^ 2) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F03AtanDown ^ 2)) = N3.frac (-14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F03AtanH2 = N3.frac (134894839197887136706196989125148073838778813076215662323374431181699142957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab58928c6dfaa5fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F03AtanH3 = N3.frac (15928323751356991721961166070577446591502896534951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef0e8fd2ffd67741
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14469630427373512271409 : Int) * (15928323751356991721961166070577446591502896534951 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-230476958009691334343383686411330375987489396641399490397849263566515959 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH3) = N3.frac (-230476958009691334343383686411330375987489396641399490397849263566515959) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-230476958009691334343383686411330375987489396641399490397849263566515959 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134894839197887136706196989125148073838778813076215662323374431181699142957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH3)) = N3.frac (134894839197887136706196989125148073838778813076215662323374431181699142957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134894839197887136706196989125148073838778813076215662323374431181699142957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134894839197887136706196989125148073838778813076215662323374431181699142957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH3)) = q11EdgeS004G019082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F03AtanDown ^ 2) 2 3 q11EdgeS004G019082F03AtanH3 q11EdgeS004G019082F03AtanH2 q11EdgeS004G019082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_05ec118cefdde0a8 : q11EdgeS004G019082F03AtanH1 = N3.frac (816499373420290167126525203439180207273464138502210699003289723435327965193882512492289590446132521) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanH1_exact : hsum (-q11EdgeS004G019082F03AtanDown ^ 2) 1 5 = q11EdgeS004G019082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120289776903 : Int) * (-120289776903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03AtanDown ^ 2) = (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) := pow_two q11EdgeS004G019082F03AtanDown
  have hBridge8 : (q11EdgeS004G019082F03AtanDown ^ 2) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F03AtanDown ^ 2)) = N3.frac (-14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F03AtanH1 = N3.frac (816499373420290167126525203439180207273464138502210699003289723435327965193882512492289590446132521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05ec118cefdde0a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F03AtanH2 = N3.frac (134894839197887136706196989125148073838778813076215662323374431181699142957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab58928c6dfaa5fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14469630427373512271409 : Int) * (134894839197887136706196989125148073838778813076215662323374431181699142957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1951878469753404865186051145365785616192367535033539142107098525408876410554699755516937674816413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH2) = N3.frac (-1951878469753404865186051145365785616192367535033539142107098525408876410554699755516937674816413) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1951878469753404865186051145365785616192367535033539142107098525408876410554699755516937674816413 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816499373420290167126525203439180207273464138502210699003289723435327965193882512492289590446132521 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH2)) = N3.frac (816499373420290167126525203439180207273464138502210699003289723435327965193882512492289590446132521) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816499373420290167126525203439180207273464138502210699003289723435327965193882512492289590446132521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816499373420290167126525203439180207273464138502210699003289723435327965193882512492289590446132521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH2)) = q11EdgeS004G019082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F03AtanDown ^ 2) 1 4 q11EdgeS004G019082F03AtanH2 q11EdgeS004G019082F03AtanH1 q11EdgeS004G019082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c5226ed14840ff6 : q11EdgeS004G019082F03AtanH0 = N3.frac (990228055004268594285197840519827163742759951097261546723054917053259715526864847891141438942477329591868601952648407152397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanH0_exact : hsum (-q11EdgeS004G019082F03AtanDown ^ 2) 0 6 = q11EdgeS004G019082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120289776903 : Int) * (-120289776903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F03AtanDown ^ 2) = (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) := pow_two q11EdgeS004G019082F03AtanDown
  have hBridge8 : (q11EdgeS004G019082F03AtanDown ^ 2) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F03AtanDown ^ 2)) = N3.frac (-14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F03AtanH0 = N3.frac (990228055004268594285197840519827163742759951097261546723054917053259715526864847891141438942477329591868601952648407152397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c5226ed14840ff6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F03AtanH1 = N3.frac (816499373420290167126525203439180207273464138502210699003289723435327965193882512492289590446132521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05ec118cefdde0a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14469630427373512271409 : Int) * (816499373420290167126525203439180207273464138502210699003289723435327965193882512492289590446132521 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3938148059191212732331040701332407874176779141989505716748935214889618949619012041272022070375735510954119256859377797363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH1) = N3.frac (-3938148059191212732331040701332407874176779141989505716748935214889618949619012041272022070375735510954119256859377797363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3938148059191212732331040701332407874176779141989505716748935214889618949619012041272022070375735510954119256859377797363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990228055004268594285197840519827163742759951097261546723054917053259715526864847891141438942477329591868601952648407152397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH1)) = N3.frac (990228055004268594285197840519827163742759951097261546723054917053259715526864847891141438942477329591868601952648407152397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990228055004268594285197840519827163742759951097261546723054917053259715526864847891141438942477329591868601952648407152397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990228055004268594285197840519827163742759951097261546723054917053259715526864847891141438942477329591868601952648407152397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082F03AtanDown ^ 2)) * q11EdgeS004G019082F03AtanH1)) = q11EdgeS004G019082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F03AtanDown ^ 2) 0 5 q11EdgeS004G019082F03AtanH1 q11EdgeS004G019082F03AtanH0 q11EdgeS004G019082F03AtanH1_exact hBridge33
theorem q11EdgeS004G019082F03AtanP0_exact : (q11EdgeS004G019082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G019082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b103fbbb73c6fa07 : q11EdgeS004G019082F03AtanP1 = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanP1_exact : (q11EdgeS004G019082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G019082F03AtanP1 = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b103fbbb73c6fa07
  have hBridge2 : q11EdgeS004G019082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120289776903 : Int) * (-120289776903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F03AtanDown ^ 2) = (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) := pow_two q11EdgeS004G019082F03AtanDown
  have hBridge10 : (q11EdgeS004G019082F03AtanDown ^ 2) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14469630427373512271409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F03AtanP0 * (q11EdgeS004G019082F03AtanDown ^ 2)) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14469630427373512271409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14469630427373512271409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F03AtanP0 * (q11EdgeS004G019082F03AtanDown ^ 2)) = q11EdgeS004G019082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F03AtanDown ^ 2) 0 q11EdgeS004G019082F03AtanP0 q11EdgeS004G019082F03AtanP1 q11EdgeS004G019082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a849946412d50891 : q11EdgeS004G019082F03AtanP2 = N3.frac (209370204704773371383614608540179110478845281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanP2_exact : (q11EdgeS004G019082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G019082F03AtanP2 = N3.frac (209370204704773371383614608540179110478845281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a849946412d50891
  have hBridge2 : q11EdgeS004G019082F03AtanP1 = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b103fbbb73c6fa07
  have hBridge3 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120289776903 : Int) * (-120289776903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F03AtanDown ^ 2) = (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) := pow_two q11EdgeS004G019082F03AtanDown
  have hBridge10 : (q11EdgeS004G019082F03AtanDown ^ 2) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14469630427373512271409 : Int) * (14469630427373512271409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (209370204704773371383614608540179110478845281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F03AtanP1 * (q11EdgeS004G019082F03AtanDown ^ 2)) = N3.frac (209370204704773371383614608540179110478845281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209370204704773371383614608540179110478845281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (209370204704773371383614608540179110478845281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F03AtanP1 * (q11EdgeS004G019082F03AtanDown ^ 2)) = q11EdgeS004G019082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F03AtanDown ^ 2) 1 q11EdgeS004G019082F03AtanP1 q11EdgeS004G019082F03AtanP2 q11EdgeS004G019082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_65a3d9b41ab81c5e : q11EdgeS004G019082F03AtanP3 = N3.frac (3029509484581609667436368229184742322535010886977611641549790870929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanP3_exact : (q11EdgeS004G019082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G019082F03AtanP3 = N3.frac (3029509484581609667436368229184742322535010886977611641549790870929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_65a3d9b41ab81c5e
  have hBridge2 : q11EdgeS004G019082F03AtanP2 = N3.frac (209370204704773371383614608540179110478845281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a849946412d50891
  have hBridge3 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120289776903 : Int) * (-120289776903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F03AtanDown ^ 2) = (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) := pow_two q11EdgeS004G019082F03AtanDown
  have hBridge10 : (q11EdgeS004G019082F03AtanDown ^ 2) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (209370204704773371383614608540179110478845281 : Int) * (14469630427373512271409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3029509484581609667436368229184742322535010886977611641549790870929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F03AtanP2 * (q11EdgeS004G019082F03AtanDown ^ 2)) = N3.frac (3029509484581609667436368229184742322535010886977611641549790870929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3029509484581609667436368229184742322535010886977611641549790870929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3029509484581609667436368229184742322535010886977611641549790870929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F03AtanP2 * (q11EdgeS004G019082F03AtanDown ^ 2)) = q11EdgeS004G019082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F03AtanDown ^ 2) 2 q11EdgeS004G019082F03AtanP2 q11EdgeS004G019082F03AtanP3 q11EdgeS004G019082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8f11600bfc972de5 : q11EdgeS004G019082F03AtanP4 = N3.frac (43835882618118705577415810706301247913563757492163933479679822924646231665852623135968961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanP4_exact : (q11EdgeS004G019082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G019082F03AtanP4 = N3.frac (43835882618118705577415810706301247913563757492163933479679822924646231665852623135968961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f11600bfc972de5
  have hBridge2 : q11EdgeS004G019082F03AtanP3 = N3.frac (3029509484581609667436368229184742322535010886977611641549790870929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_65a3d9b41ab81c5e
  have hBridge3 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120289776903 : Int) * (-120289776903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F03AtanDown ^ 2) = (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) := pow_two q11EdgeS004G019082F03AtanDown
  have hBridge10 : (q11EdgeS004G019082F03AtanDown ^ 2) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3029509484581609667436368229184742322535010886977611641549790870929 : Int) * (14469630427373512271409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (43835882618118705577415810706301247913563757492163933479679822924646231665852623135968961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F03AtanP3 * (q11EdgeS004G019082F03AtanDown ^ 2)) = N3.frac (43835882618118705577415810706301247913563757492163933479679822924646231665852623135968961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43835882618118705577415810706301247913563757492163933479679822924646231665852623135968961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (43835882618118705577415810706301247913563757492163933479679822924646231665852623135968961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F03AtanP3 * (q11EdgeS004G019082F03AtanDown ^ 2)) = q11EdgeS004G019082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F03AtanDown ^ 2) 3 q11EdgeS004G019082F03AtanP3 q11EdgeS004G019082F03AtanP4 q11EdgeS004G019082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_98bca3047d88a7ea : q11EdgeS004G019082F03AtanP5 = N3.frac (634289020941904083806742238085380393787552171110270887110418144321016433729763536063265671383332978271231736049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanP5_exact : (q11EdgeS004G019082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G019082F03AtanP5 = N3.frac (634289020941904083806742238085380393787552171110270887110418144321016433729763536063265671383332978271231736049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98bca3047d88a7ea
  have hBridge2 : q11EdgeS004G019082F03AtanP4 = N3.frac (43835882618118705577415810706301247913563757492163933479679822924646231665852623135968961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f11600bfc972de5
  have hBridge3 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120289776903 : Int) * (-120289776903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F03AtanDown ^ 2) = (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) := pow_two q11EdgeS004G019082F03AtanDown
  have hBridge10 : (q11EdgeS004G019082F03AtanDown ^ 2) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43835882618118705577415810706301247913563757492163933479679822924646231665852623135968961 : Int) * (14469630427373512271409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (634289020941904083806742238085380393787552171110270887110418144321016433729763536063265671383332978271231736049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F03AtanP4 * (q11EdgeS004G019082F03AtanDown ^ 2)) = N3.frac (634289020941904083806742238085380393787552171110270887110418144321016433729763536063265671383332978271231736049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (634289020941904083806742238085380393787552171110270887110418144321016433729763536063265671383332978271231736049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (634289020941904083806742238085380393787552171110270887110418144321016433729763536063265671383332978271231736049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F03AtanP4 * (q11EdgeS004G019082F03AtanDown ^ 2)) = q11EdgeS004G019082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F03AtanDown ^ 2) 4 q11EdgeS004G019082F03AtanP4 q11EdgeS004G019082F03AtanP5 q11EdgeS004G019082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_865cc7028b2c096a : q11EdgeS004G019082F03AtanP6 = N3.frac (9177927717169930263307396838918367758553457367106469484366675198214154346736325179154161455676312089910548658561707770734868337323041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanP6_exact : (q11EdgeS004G019082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G019082F03AtanP6 = N3.frac (9177927717169930263307396838918367758553457367106469484366675198214154346736325179154161455676312089910548658561707770734868337323041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_865cc7028b2c096a
  have hBridge2 : q11EdgeS004G019082F03AtanP5 = N3.frac (634289020941904083806742238085380393787552171110270887110418144321016433729763536063265671383332978271231736049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98bca3047d88a7ea
  have hBridge3 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120289776903 : Int) * (-120289776903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14469630427373512271409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F03AtanDown ^ 2) = (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanDown) := pow_two q11EdgeS004G019082F03AtanDown
  have hBridge10 : (q11EdgeS004G019082F03AtanDown ^ 2) = N3.frac (14469630427373512271409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (634289020941904083806742238085380393787552171110270887110418144321016433729763536063265671383332978271231736049 : Int) * (14469630427373512271409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9177927717169930263307396838918367758553457367106469484366675198214154346736325179154161455676312089910548658561707770734868337323041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F03AtanP5 * (q11EdgeS004G019082F03AtanDown ^ 2)) = N3.frac (9177927717169930263307396838918367758553457367106469484366675198214154346736325179154161455676312089910548658561707770734868337323041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9177927717169930263307396838918367758553457367106469484366675198214154346736325179154161455676312089910548658561707770734868337323041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9177927717169930263307396838918367758553457367106469484366675198214154346736325179154161455676312089910548658561707770734868337323041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F03AtanP5 * (q11EdgeS004G019082F03AtanDown ^ 2)) = q11EdgeS004G019082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F03AtanDown ^ 2) 5 q11EdgeS004G019082F03AtanP5 q11EdgeS004G019082F03AtanP6 q11EdgeS004G019082F03AtanP5_exact hBridge19
def q11EdgeS004G019082F03AtanSeries : QI := ⟨((-1872004771576170848512393740757903119934402669311005083967504480481906754894693042090809039435500146609041410875877412572874096321688863025925502190691951068263 : Rat) / (5005 * 2 ^ 520)), ((-1872004771559696408642363921774524973393537224978894266524816109453466391811270452711619107905083797560643177675929079769580626587674854243462720617132696779673 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G019082F03AtanShifted : QI := ⟨((222828095850507928033490092956483447054422801637082028910697884435880721978289221972369726227234768106633880096916432950585646766952241103986123120830010603219273267365989961 : Rat) / (477313995361328125 * 2 ^ 520)), ((222828095852079053054889412726565143389676503593975300404144415226749252886629855268612781109601102791890041233682762987793711587482977119013987302682144935005613314400924087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G019082F03AtanPositive : QI := ⟨((2350657790643531716942107101480701351824704920176238761583386954403541542022781439465676768634830825151074050543856469724453979019153922370664209583830626636492711100281966153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2350657790645102841971698081247043143189666629349443099955255631914632842566804009410580398342699857909925595086668374914932137766713877463392639950188839164395005787609313719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G019082F03AtanValue : QI := ⟨((1577565215667 : Rat) / 1099511627776), ((1577565215669 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b3bfb61bda9ffd68 : q11EdgeS004G019082F03AtanSeries.lo = N3.frac (-1872004771576170848512393740757903119934402669311005083967504480481906754894693042090809039435500146609041410875877412572874096321688863025925502190691951068263) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b761365a55bd686 : q11EdgeS004G019082F03AtanSeries.hi = N3.frac (-1872004771559696408642363921774524973393537224978894266524816109453466391811270452711619107905083797560643177675929079769580626587674854243462720617132696779673) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanSeries_exact : atser q11EdgeS004G019082F03AtanRatio = q11EdgeS004G019082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082F03AtanRatio q11EdgeS004G019082F03AtanDown q11EdgeS004G019082F03AtanUp q11EdgeS004G019082F03AtanH0 q11EdgeS004G019082F03AtanP6 q11EdgeS004G019082F03AtanSeries
    q11EdgeS004G019082F03AtanDown_exact q11EdgeS004G019082F03AtanUp_exact q11EdgeS004G019082F03AtanH0_exact q11EdgeS004G019082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F03AtanDown = N3.frac (-120289776903) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082F03AtanUp = N3.frac (-60144888451) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G019082F03AtanH0 = N3.frac (990228055004268594285197840519827163742759951097261546723054917053259715526864847891141438942477329591868601952648407152397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c5226ed14840ff6
  have hBridge7 : q11EdgeS004G019082F03AtanP6 = N3.frac (9177927717169930263307396838918367758553457367106469484366675198214154346736325179154161455676312089910548658561707770734868337323041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_865cc7028b2c096a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-120289776903 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120289776902 rfl
  have hBridge11 : q11EdgeS004G019082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-120289776903 : Int) * (990228055004268594285197840519827163742759951097261546723054917053259715526864847891141438942477329591868601952648407152397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-119114311819555081919255868991347383074735844998972781509556986698953781349643817655858433720408994226741074171774587066360144651686491 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanH0) = N3.frac (-119114311819555081919255868991347383074735844998972781509556986698953781349643817655858433720408994226741074171774587066360144651686491) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G019082F03AtanDown) = N3.frac (120289776903) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-120289776903) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (120289776903 : Int) * (9177927717169930263307396838918367758553457367106469484366675198214154346736325179154161455676312089910548658561707770734868337323041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1104010877530230993913314812663177885505303556688558984922444805841043930385720261966515587747345304277141575364713748600378784659667150131522023 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G019082F03AtanDown) * q11EdgeS004G019082F03AtanP6) = N3.frac (1104010877530230993913314812663177885505303556688558984922444805841043930385720261966515587747345304277141575364713748600378784659667150131522023) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1104010877530230993913314812663177885505303556688558984922444805841043930385720261966515587747345304277141575364713748600378784659667150131522023 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1104010877530230993913314812663177885505303556688558984922444805841043930385720261966515587747345304277141575364713748600378784659667150131522023 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G019082F03AtanDown) * q11EdgeS004G019082F03AtanP6) / (13 : Rat)) = N3.frac (1104010877530230993913314812663177885505303556688558984922444805841043930385720261966515587747345304277141575364713748600378784659667150131522023) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-119114311819555081919255868991347383074735844998972781509556986698953781349643817655858433720408994226741074171774587066360144651686491 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1104010877530230993913314812663177885505303556688558984922444805841043930385720261966515587747345304277141575364713748600378784659667150131522023 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1872004771576170848512393740757903119934402669311005083967504480481906754894693042090809039435500146609041410875877412572874096321688863025925502190691951068263 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanH0) - (((-q11EdgeS004G019082F03AtanDown) * q11EdgeS004G019082F03AtanP6) / (13 : Rat))) = N3.frac (-1872004771576170848512393740757903119934402669311005083967504480481906754894693042090809039435500146609041410875877412572874096321688863025925502190691951068263) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-119114311819555081919255868991347383074735844998972781509556986698953781349643817655858433720408994226741074171774587066360144651686491 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1104010877530230993913314812663177885505303556688558984922444805841043930385720261966515587747345304277141575364713748600378784659667150131522023 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1872004771575320760136695462892589867528652022339166000228854290063516472394195438264412034833785929606475954991584013559843266735266571361737558485090679110553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanH0) + (((-q11EdgeS004G019082F03AtanDown) * q11EdgeS004G019082F03AtanP6) / (13 : Rat))) = N3.frac (-1872004771575320760136695462892589867528652022339166000228854290063516472394195438264412034833785929606475954991584013559843266735266571361737558485090679110553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-60144888451 : Int) * 1099511627776 - (-120289776903 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G019082F03AtanUp - q11EdgeS004G019082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1872004771575320760136695462892589867528652022339166000228854290063516472394195438264412034833785929606475954991584013559843266735266571361737558485090679110553 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1872004771559696408642363921774524973393537224978894266524816109453466391811270452711619107905083797560643177675929079769580626587674854243462720617132696779673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanH0) + (((-q11EdgeS004G019082F03AtanDown) * q11EdgeS004G019082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G019082F03AtanUp - q11EdgeS004G019082F03AtanDown)) = N3.frac (-1872004771559696408642363921774524973393537224978894266524816109453466391811270452711619107905083797560643177675929079769580626587674854243462720617132696779673) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G019082F03AtanSeries.lo = N3.frac (-1872004771576170848512393740757903119934402669311005083967504480481906754894693042090809039435500146609041410875877412572874096321688863025925502190691951068263) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3bfb61bda9ffd68
  have hBridge53 : q11EdgeS004G019082F03AtanSeries.hi = N3.frac (-1872004771559696408642363921774524973393537224978894266524816109453466391811270452711619107905083797560643177675929079769580626587674854243462720617132696779673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b761365a55bd686
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1872004771576170848512393740757903119934402669311005083967504480481906754894693042090809039435500146609041410875877412572874096321688863025925502190691951068263 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1872004771576170848512393740757903119934402669311005083967504480481906754894693042090809039435500146609041410875877412572874096321688863025925502190691951068263 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanH0) - (((-q11EdgeS004G019082F03AtanDown) * q11EdgeS004G019082F03AtanP6) / (13 : Rat))) = q11EdgeS004G019082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1872004771559696408642363921774524973393537224978894266524816109453466391811270452711619107905083797560643177675929079769580626587674854243462720617132696779673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1872004771559696408642363921774524973393537224978894266524816109453466391811270452711619107905083797560643177675929079769580626587674854243462720617132696779673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G019082F03AtanDown * q11EdgeS004G019082F03AtanH0) + (((-q11EdgeS004G019082F03AtanDown) * q11EdgeS004G019082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G019082F03AtanUp - q11EdgeS004G019082F03AtanDown)) = q11EdgeS004G019082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_224ea1273471e0ab : q11EdgeS004G019082F03AtanShifted.lo = N3.frac (222828095850507928033490092956483447054422801637082028910697884435880721978289221972369726227234768106633880096916432950585646766952241103986123120830010603219273267365989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_752c19bd04a35265 : q11EdgeS004G019082F03AtanShifted.hi = N3.frac (222828095852079053054889412726565143389676503593975300404144415226749252886629855268612781109601102791890041233682762987793711587482977119013987302682144935005613314400924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanShifted_exact : atanS q11EdgeS004G019082F03AtanReduced = q11EdgeS004G019082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082F03AtanReduced q11EdgeS004G019082F03AtanRatio q11EdgeS004G019082F03AtanIndex q11EdgeS004G019082F03AtanSeries q11EdgeS004G019082F03AtanShifted
    q11EdgeS004G019082F03AtanIndex_exact q11EdgeS004G019082F03AtanRatio_exact q11EdgeS004G019082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082F03AtanSeries.lo = N3.frac (-1872004771576170848512393740757903119934402669311005083967504480481906754894693042090809039435500146609041410875877412572874096321688863025925502190691951068263) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3bfb61bda9ffd68
  have hBridge9 : q11EdgeS004G019082F03AtanSeries.hi = N3.frac (-1872004771559696408642363921774524973393537224978894266524816109453466391811270452711619107905083797560643177675929079769580626587674854243462720617132696779673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b761365a55bd686
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1872004771576170848512393740757903119934402669311005083967504480481906754894693042090809039435500146609041410875877412572874096321688863025925502190691951068263 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (222828095850507928033490092956483447054422801637082028910697884435880721978289221972369726227234768106633880096916432950585646766952241103986123120830010603219273267365989961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G019082F03AtanSeries.lo) = N3.frac (222828095850507928033490092956483447054422801637082028910697884435880721978289221972369726227234768106633880096916432950585646766952241103986123120830010603219273267365989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1872004771559696408642363921774524973393537224978894266524816109453466391811270452711619107905083797560643177675929079769580626587674854243462720617132696779673 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (222828095852079053054889412726565143389676503593975300404144415226749252886629855268612781109601102791890041233682762987793711587482977119013987302682144935005613314400924087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G019082F03AtanSeries.hi) = N3.frac (222828095852079053054889412726565143389676503593975300404144415226749252886629855268612781109601102791890041233682762987793711587482977119013987302682144935005613314400924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082F03AtanShifted.lo = N3.frac (222828095850507928033490092956483447054422801637082028910697884435880721978289221972369726227234768106633880096916432950585646766952241103986123120830010603219273267365989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_224ea1273471e0ab
  have hBridge21 : q11EdgeS004G019082F03AtanShifted.hi = N3.frac (222828095852079053054889412726565143389676503593975300404144415226749252886629855268612781109601102791890041233682762987793711587482977119013987302682144935005613314400924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_752c19bd04a35265
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (222828095850507928033490092956483447054422801637082028910697884435880721978289221972369726227234768106633880096916432950585646766952241103986123120830010603219273267365989961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (222828095850507928033490092956483447054422801637082028910697884435880721978289221972369726227234768106633880096916432950585646766952241103986123120830010603219273267365989961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G019082F03AtanSeries.lo) = q11EdgeS004G019082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (222828095852079053054889412726565143389676503593975300404144415226749252886629855268612781109601102791890041233682762987793711587482977119013987302682144935005613314400924087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (222828095852079053054889412726565143389676503593975300404144415226749252886629855268612781109601102791890041233682762987793711587482977119013987302682144935005613314400924087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G019082F03AtanSeries.hi) = q11EdgeS004G019082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4658807907a635fb : q11EdgeS004G019082F03AtanPositive.lo = N3.frac (2350657790643531716942107101480701351824704920176238761583386954403541542022781439465676768634830825151074050543856469724453979019153922370664209583830626636492711100281966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_298260247d6d62d5 : q11EdgeS004G019082F03AtanPositive.hi = N3.frac (2350657790645102841971698081247043143189666629349443099955255631914632842566804009410580398342699857909925595086668374914932137766713877463392639950188839164395005787609313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F03AtanPositive_exact : atanP q11EdgeS004G019082F03AtanMagnitude = q11EdgeS004G019082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082F03AtanMagnitude q11EdgeS004G019082F03AtanReduced q11EdgeS004G019082F03AtanShifted q11EdgeS004G019082F03AtanPositive
    q11EdgeS004G019082F03AtanReduced_exact q11EdgeS004G019082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F03AtanMagnitude = N3.frac (1279157037231492275349) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (1 : Int) * 175057792790000000000 < (1279157037231492275349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1104099244441492275348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082F03AtanShifted.lo = N3.frac (222828095850507928033490092956483447054422801637082028910697884435880721978289221972369726227234768106633880096916432950585646766952241103986123120830010603219273267365989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_224ea1273471e0ab
  have hBridge24 : q11EdgeS004G019082F03AtanShifted.hi = N3.frac (222828095852079053054889412726565143389676503593975300404144415226749252886629855268612781109601102791890041233682762987793711587482977119013987302682144935005613314400924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_752c19bd04a35265
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (222828095852079053054889412726565143389676503593975300404144415226749252886629855268612781109601102791890041233682762987793711587482977119013987302682144935005613314400924087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2350657790643531716942107101480701351824704920176238761583386954403541542022781439465676768634830825151074050543856469724453979019153922370664209583830626636492711100281966153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082F03AtanShifted.hi) = N3.frac (2350657790643531716942107101480701351824704920176238761583386954403541542022781439465676768634830825151074050543856469724453979019153922370664209583830626636492711100281966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (222828095850507928033490092956483447054422801637082028910697884435880721978289221972369726227234768106633880096916432950585646766952241103986123120830010603219273267365989961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2350657790645102841971698081247043143189666629349443099955255631914632842566804009410580398342699857909925595086668374914932137766713877463392639950188839164395005787609313719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082F03AtanShifted.lo) = N3.frac (2350657790645102841971698081247043143189666629349443099955255631914632842566804009410580398342699857909925595086668374914932137766713877463392639950188839164395005787609313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082F03AtanPositive.lo = N3.frac (2350657790643531716942107101480701351824704920176238761583386954403541542022781439465676768634830825151074050543856469724453979019153922370664209583830626636492711100281966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4658807907a635fb
  have hBridge46 : q11EdgeS004G019082F03AtanPositive.hi = N3.frac (2350657790645102841971698081247043143189666629349443099955255631914632842566804009410580398342699857909925595086668374914932137766713877463392639950188839164395005787609313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_298260247d6d62d5
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2350657790643531716942107101480701351824704920176238761583386954403541542022781439465676768634830825151074050543856469724453979019153922370664209583830626636492711100281966153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2350657790643531716942107101480701351824704920176238761583386954403541542022781439465676768634830825151074050543856469724453979019153922370664209583830626636492711100281966153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082F03AtanShifted.hi) = q11EdgeS004G019082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2350657790645102841971698081247043143189666629349443099955255631914632842566804009410580398342699857909925595086668374914932137766713877463392639950188839164395005787609313719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2350657790645102841971698081247043143189666629349443099955255631914632842566804009410580398342699857909925595086668374914932137766713877463392639950188839164395005787609313719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082F03AtanShifted.lo) = q11EdgeS004G019082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082F03AtanValue_exact : atanI q11EdgeS004G019082F03AtanArgument = q11EdgeS004G019082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082F03AtanArgument q11EdgeS004G019082F03AtanMagnitude q11EdgeS004G019082F03AtanPositive q11EdgeS004G019082F03AtanValue
    q11EdgeS004G019082F03AtanMagnitude_exact q11EdgeS004G019082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F03AtanArgument = N3.frac (1279157037231492275349) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (0 : Int) * 175057792790000000000 ≤ (1279157037231492275349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1279157037231492275349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082F03AtanPositive.lo = N3.frac (2350657790643531716942107101480701351824704920176238761583386954403541542022781439465676768634830825151074050543856469724453979019153922370664209583830626636492711100281966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4658807907a635fb
  have hBridge10 : q11EdgeS004G019082F03AtanPositive.hi = N3.frac (2350657790645102841971698081247043143189666629349443099955255631914632842566804009410580398342699857909925595086668374914932137766713877463392639950188839164395005787609313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_298260247d6d62d5
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1577565215667 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2350657790643531716942107101480701351824704920176238761583386954403541542022781439465676768634830825151074050543856469724453979019153922370664209583830626636492711100281966153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 646734867054821057063055151526102722382367426049483843430865793834572549609379352382422232320209169149934118586352002482368402457685139323908539066331729430328577462766665728 rfl
  have hInt13 : (2350657790643531716942107101480701351824704920176238761583386954403541542022781439465676768634830825151074050543856469724453979019153922370664209583830626636492711100281966153 : Int) * 1099511627776 < ((1577565215667 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 991597132197197948878546291736110653302061917995070083705521535897542415491160262336654448888905861504084666819491813057744834443530499899282388992150958569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G019082F03AtanPositive.lo) = N3.frac (1577565215667) 1099511627776 := root129_rdn_cert (1577565215667 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1577565215669 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2350657790645102841971698081247043143189666629349443099955255631914632842566804009410580398342699857909925595086668374914932137766713877463392639950188839164395005787609313719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 735873106527996381498596868728719091638951287123357133422878619413547811512644273213177116018623951094802929354931847247234857715766993328703896667456891779257458715938258943 rfl
  have hInt17 : (2350657790645102841971698081247043143189666629349443099955255631914632842566804009410580398342699857909925595086668374914932137766713877463392639950188839164395005787609313719 : Int) * 1099511627776 ≤ (1577565215669 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 902458892724022624443004574533494284045478056921196793713508710318567153587895341505899565190491079559215856050911968292878379185448645894487031391025796220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G019082F03AtanPositive.hi) = N3.frac (1577565215669) 1099511627776 := root129_rup_cert (1577565215669 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082F03AtanValue.lo = N3.frac (1577565215667) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G019082F03AtanValue.hi = N3.frac (1577565215669) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1577565215667 : Int) * 1099511627776 = (1577565215667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082F03AtanPositive.lo) = q11EdgeS004G019082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1577565215669 : Int) * 1099511627776 = (1577565215669 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082F03AtanPositive.hi) = q11EdgeS004G019082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082F03 : EV := ⟨⟨((11084214123 : Rat) / 2147483648), ((709389703873 : Rat) / 137438953472)⟩, ⟨((3801138353281 : Rat) / 2199023255552), ((3801138353283 : Rat) / 2199023255552)⟩, ⟨((1577565215667 : Rat) / 1099511627776), ((1577565215669 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G019082F03AtU_exact : edge q11EdgeS004G019082F03U q11EdgeS004G019082Y = q11EdgeS004G019082F03 := by
  refine q11Edge082_exact q11EdgeS004G019082F03U q11EdgeS004G019082Y q11EdgeS004G019082F03LogArgument q11EdgeS004G019082F03AtanArgument q11EdgeS004G019082F03LogValue q11EdgeS004G019082F03AtanValue q11EdgeS004G019082F03
    q11EdgeS004G019082F03LogArgument_exact q11EdgeS004G019082F03AtanArgument_exact q11EdgeS004G019082F03LogValue_exact q11EdgeS004G019082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F03U = N3.frac (1279157037231492275349) (229218770443457005000) := rfl
  have hBridge5 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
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
  have hInt17 : 0 < (229218770443457005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229218770443457004999 rfl
  have hInt18 : (0 : Int) * 229218770443457005000 ≤ (1279157037231492275349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1279157037231492275349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082F03LogValue.lo = N3.frac (3801138353281) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G019082F03LogValue.hi = N3.frac (3801138353283) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3801138353281 : Int) * (2199023255552 : Int) = (3801138353281 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.lo) = N3.frac (3801138353281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3801138353283 : Int) * (2199023255552 : Int) = (3801138353283 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.hi) = N3.frac (3801138353283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082F03AtanValue.lo = N3.frac (1577565215667) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G019082F03AtanValue.hi = N3.frac (1577565215669) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3801138353281 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1602115097729 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.lo) - (1 : Rat)) = N3.frac (1602115097729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1279157037231492275349 : Int) * (1602115097729 : Int) * (504057406814197377872439541760000 : Int) = (2049356801714870338317271712582421 : Int) * 229218770443457005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.lo) - (1 : Rat))) = N3.frac (2049356801714870338317271712582421) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (1577565215667 : Int) * (393794849073591701462843392 : Int) = (431507944745227105688953125 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082F03AtanValue.lo) = N3.frac (431507944745227105688953125) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2049356801714870338317271712582421 : Int) * 393794849073591701462843392 + (431507944745227105688953125 : Int) * 504057406814197377872439541760000) * (504057406814197377872439541760000 : Int) = (2601686970988761033599131712582421 : Int) * 504057406814197377872439541760000 * 393794849073591701462843392 := rfl
  have hBridge57 : ((q11EdgeS004G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F03AtanValue.lo)) = N3.frac (2601686970988761033599131712582421) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3801138353283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1602115097731 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.hi) - (1 : Rat)) = N3.frac (1602115097731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1279157037231492275349 : Int) * (1602115097731 : Int) * (504057406814197377872439541760000 : Int) = (2049356801717428652391734697133119 : Int) * 229218770443457005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.hi) - (1 : Rat))) = N3.frac (2049356801717428652391734697133119) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (1577565215669 : Int) * (393794849073591701462843392 : Int) = (431507944745774161291421875 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082F03AtanValue.hi) = N3.frac (431507944745774161291421875) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2049356801717428652391734697133119 : Int) * 393794849073591701462843392 + (431507944745774161291421875 : Int) * 504057406814197377872439541760000) * (504057406814197377872439541760000 : Int) = (2601686970992019578844754697133119 : Int) * 504057406814197377872439541760000 * 393794849073591701462843392 := rfl
  have hBridge77 : ((q11EdgeS004G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F03AtanValue.hi)) = N3.frac (2601686970992019578844754697133119) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (504057406814197377872439541760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5675117630976 : Int) * 504057406814197377872439541760000 ≤ (2601686970988761033599131712582421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169829739751361806922072715165696 rfl
  have hInt80 : (2601686970988761033599131712582421 : Int) * 1099511627776 < ((5675117630976 : Int)+1) * 504057406814197377872439541760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334227667062835570950366826594303 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F03AtanValue.lo))) = N3.frac (5675117630976) 1099511627776 := root129_rdn_cert (5675117630976 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (504057406814197377872439541760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5675117630984 : Int)-1) * 504057406814197377872439541760000 < (2601686970992019578844754697133119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224236279248653644352253899833343 rfl
  have hInt84 : (2601686970992019578844754697133119 : Int) * 1099511627776 ≤ (5675117630984 : Int) * 504057406814197377872439541760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279821127565543733520185641926656 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F03AtanValue.hi))) = N3.frac (5675117630984) 1099511627776 := root129_rup_cert (5675117630984 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082F03.g.lo = N3.frac (11084214123) (2147483648) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5675117630976 : Int) * 2147483648 = (11084214123 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F03AtanValue.lo))) = q11EdgeS004G019082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082F03.g.hi = N3.frac (709389703873) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5675117630984 : Int) * 137438953472 = (709389703873 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F03AtanValue.hi))) = q11EdgeS004G019082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082F03.l.lo = N3.frac (3801138353281) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3801138353281 : Int) * 2199023255552 = (3801138353281 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.lo) = q11EdgeS004G019082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082F03.l.hi = N3.frac (3801138353283) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3801138353283 : Int) * 2199023255552 = (3801138353283 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F03LogValue.hi) = q11EdgeS004G019082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082F03.a.lo = N3.frac (1577565215667) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1577565215667 : Int) * 1099511627776 = (1577565215667 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G019082F03AtanValue.lo = q11EdgeS004G019082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082F03.a.hi = N3.frac (1577565215669) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1577565215669 : Int) * 1099511627776 = (1577565215669 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G019082F03AtanValue.hi = q11EdgeS004G019082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082F03_exact : edge (q11EdgeS004G019082X + frequencyEdge 3) q11EdgeS004G019082Y = q11EdgeS004G019082F03 := by
  rw [q11EdgeS004G019082F03U_exact]
  exact q11EdgeS004G019082F03AtU_exact

end Li2Lean.P0.Q11Data
end
