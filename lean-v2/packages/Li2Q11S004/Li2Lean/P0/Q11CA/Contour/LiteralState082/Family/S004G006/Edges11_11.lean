/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G006.Coordinates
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
def q11EdgeS004G006082F02U : Rat := ((6385717213786091556661 : Rat) / 1357548392963695445000)
def q11EdgeS004G006082F02LogArgument : Rat := ((41482377493870148242251789947039714173468921 : Rat) / 1842937639238312068403657790713748025000000)
def q11EdgeS004G006082F02AtanArgument : Rat := ((6385717213786091556661 : Rat) / 839638707675000000000)
theorem q11EdgeS004G006082F02U_exact : q11EdgeS004G006082X + frequencyEdge 2 = q11EdgeS004G006082F02U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 2 + (5 : Int) * 1357548392963695445000) * (1357548392963695445000 : Int) = (6385717213786091556661 : Int) * 1357548392963695445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G006082X + frequencyEdge 2) = N3.frac (6385717213786091556661) (1357548392963695445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082F02U = N3.frac (6385717213786091556661) (1357548392963695445000) := rfl
  have hInt9 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6385717213786091556661 : Int) * 1357548392963695445000 = (6385717213786091556661 : Int) * 1357548392963695445000 := rfl
  have hBridge12 : (q11EdgeS004G006082X + frequencyEdge 2) = q11EdgeS004G006082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082F02LogArgument_exact : q11EdgeS004G006082F02U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082F02LogArgument := by
  have hBridge1 : q11EdgeS004G006082F02U = N3.frac (6385717213786091556661) (1357548392963695445000) := rfl
  have hInt2 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6385717213786091556661 : Int) * (6385717213786091556661 : Int) * (1842937639238312068403657790713748025000000 : Int) = (40777384334444004138346164947039714173468921 : Int) * 1357548392963695445000 * 1357548392963695445000 := rfl
  have hBridge6 : (q11EdgeS004G006082F02U * q11EdgeS004G006082F02U) = N3.frac (40777384334444004138346164947039714173468921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02U ^ 2) = (q11EdgeS004G006082F02U * q11EdgeS004G006082F02U) := pow_two q11EdgeS004G006082F02U
  have hBridge8 : (q11EdgeS004G006082F02U ^ 2) = N3.frac (40777384334444004138346164947039714173468921) (1842937639238312068403657790713748025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt10 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167927741535000000 : Int) * (167927741535000000 : Int) * (73717505569532482736146311628549921 : Int) = (28199726377045764156225000000000000 : Int) * 271509678592739089 * 271509678592739089 := rfl
  have hBridge14 : (q11EdgeS004G006082Y * q11EdgeS004G006082Y) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G006082Y ^ 2) = (q11EdgeS004G006082Y * q11EdgeS004G006082Y) := pow_two q11EdgeS004G006082Y
  have hBridge16 : (q11EdgeS004G006082Y ^ 2) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := hBridge15.trans hBridge14
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40777384334444004138346164947039714173468921 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 1842937639238312068403657790713748025000000) * (1842937639238312068403657790713748025000000 : Int) = (41482377493870148242251789947039714173468921 : Int) * 1842937639238312068403657790713748025000000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082F02U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (41482377493870148242251789947039714173468921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082F02LogArgument = N3.frac (41482377493870148242251789947039714173468921) (1842937639238312068403657790713748025000000) := rfl
  have hInt23 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41482377493870148242251789947039714173468921 : Int) * 1842937639238312068403657790713748025000000 = (41482377493870148242251789947039714173468921 : Int) * 1842937639238312068403657790713748025000000 := rfl
  have hBridge26 : ((q11EdgeS004G006082F02U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082F02AtanArgument_exact : q11EdgeS004G006082F02U / q11EdgeS004G006082Y = q11EdgeS004G006082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G006082F02U = N3.frac (6385717213786091556661) (1357548392963695445000) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6385717213786091556661 : Int) * 271509678592739089 * (839638707675000000000 : Int) = (6385717213786091556661 : Int) * 1357548392963695445000 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082F02U / q11EdgeS004G006082Y) = N3.frac (6385717213786091556661) (839638707675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082F02AtanArgument = N3.frac (6385717213786091556661) (839638707675000000000) := rfl
  have hInt10 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6385717213786091556661 : Int) * 839638707675000000000 = (6385717213786091556661 : Int) * 839638707675000000000 := rfl
  have hBridge13 : (q11EdgeS004G006082F02U / q11EdgeS004G006082Y) = q11EdgeS004G006082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082F02LogK : Int := 5
def q11EdgeS004G006082F02LogDown : Rat := ((773397649071 : Rat) / 1099511627776)
def q11EdgeS004G006082F02LogUp : Rat := ((48337353067 : Rat) / 68719476736)
def q11EdgeS004G006082F02LogY : Rat := ((-326113978705 : Rat) / 1872909276847)
theorem q11EdgeS004G006082F02LogK_exact : logRed q11EdgeS004G006082F02LogArgument = q11EdgeS004G006082F02LogK := by
  have hBridge1 : q11EdgeS004G006082F02LogArgument = N3.frac (41482377493870148242251789947039714173468921) (1842937639238312068403657790713748025000000) := rfl
  have hInt2 : (1842937639238312068403657790713748025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-833729377569689473897964434798244887030519 : Int) * 41482377493870148242251789947039714173468921 + (18766276205834777963739358983584318939435561 : Int) * 1842937639238312068403657790713748025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082F02LogArgument.num = (41482377493870148242251789947039714173468921 : Int) ∧ q11EdgeS004G006082F02LogArgument.den = (1842937639238312068403657790713748025000000 : Nat) := N3.canonical hInt2 (-833729377569689473897964434798244887030519) (18766276205834777963739358983584318939435561) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 41482377493870148242251789947039714173468921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41482377493870148242251789947039714173468921 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41482377493870148242251789947039714173468921 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1842937639238312068403657790713748025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1842937639238312068403657790713748025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1842937639238312068403657790713748025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29487002227812993094458524651419968400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41482377493870148242251789947039714173468921 : Int) * 1 * (29487002227812993094458524651419968400000000 : Int) = (41482377493870148242251789947039714173468921 : Int) * 1842937639238312068403657790713748025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082F02LogArgument / pow2z (4 : Int)) = N3.frac (41482377493870148242251789947039714173468921) (29487002227812993094458524651419968400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (29487002227812993094458524651419968400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29487002227812993094458524651419968399999999 rfl
  have hInt41 : (4 : Int) * 29487002227812993094458524651419968400000000 < (41482377493870148242251789947039714173468921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6499123570358472348921271235439268920406762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G006082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G006082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41482377493870148242251789947039714173468921 : Int) - (Nat.log2 1842937639238312068403657790713748025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G006082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G006082F02LogDown_exact : rdn (q11EdgeS004G006082F02LogArgument / pow2z q11EdgeS004G006082F02LogK) = q11EdgeS004G006082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G006082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G006082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F02LogArgument = N3.frac (41482377493870148242251789947039714173468921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58974004455625986188917049302839936800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41482377493870148242251789947039714173468921 : Int) * 1 * (58974004455625986188917049302839936800000000 : Int) = (41482377493870148242251789947039714173468921 : Int) * 1842937639238312068403657790713748025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F02LogArgument / pow2z q11EdgeS004G006082F02LogK) = N3.frac (41482377493870148242251789947039714173468921) (58974004455625986188917049302839936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (58974004455625986188917049302839936800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (773397649071 : Int) * 58974004455625986188917049302839936800000000 ≤ (41482377493870148242251789947039714173468921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19857297648329938072662318458373048456349696 rfl
  have hInt18 : (41482377493870148242251789947039714173468921 : Int) * 1099511627776 < ((773397649071 : Int)+1) * 58974004455625986188917049302839936800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39116706807296048116254730844466888343650303 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082F02LogArgument / pow2z q11EdgeS004G006082F02LogK)) = N3.frac (773397649071) 1099511627776 := root129_rdn_cert (773397649071 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082F02LogDown = N3.frac (773397649071) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (773397649071 : Int) * 1099511627776 = (773397649071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082F02LogArgument / pow2z q11EdgeS004G006082F02LogK)) = q11EdgeS004G006082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082F02LogUp_exact : rup (q11EdgeS004G006082F02LogArgument / pow2z q11EdgeS004G006082F02LogK) = q11EdgeS004G006082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G006082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G006082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F02LogArgument = N3.frac (41482377493870148242251789947039714173468921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58974004455625986188917049302839936800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41482377493870148242251789947039714173468921 : Int) * 1 * (58974004455625986188917049302839936800000000 : Int) = (41482377493870148242251789947039714173468921 : Int) * 1842937639238312068403657790713748025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F02LogArgument / pow2z q11EdgeS004G006082F02LogK) = N3.frac (41482377493870148242251789947039714173468921) (58974004455625986188917049302839936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (58974004455625986188917049302839936800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((773397649072 : Int)-1) * 58974004455625986188917049302839936800000000 < (41482377493870148242251789947039714173468921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19857297648329938072662318458373048456349695 rfl
  have hInt18 : (41482377493870148242251789947039714173468921 : Int) * 1099511627776 ≤ (773397649072 : Int) * 58974004455625986188917049302839936800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39116706807296048116254730844466888343650304 rfl
  have hBridge19 : (rup (q11EdgeS004G006082F02LogArgument / pow2z q11EdgeS004G006082F02LogK)) = N3.frac (773397649072) 1099511627776 := root129_rup_cert (773397649072 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082F02LogUp = N3.frac (48337353067) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (773397649072 : Int) * 68719476736 = (48337353067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082F02LogArgument / pow2z q11EdgeS004G006082F02LogK)) = q11EdgeS004G006082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082F02LogY_exact : logCoordinate q11EdgeS004G006082F02LogDown = q11EdgeS004G006082F02LogY := by
  have hBridge1 : q11EdgeS004G006082F02LogDown = N3.frac (773397649071) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((773397649071 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-326113978705 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082F02LogDown - (1 : Rat)) = N3.frac (-326113978705) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((773397649071 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1872909276847 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082F02LogDown + (1 : Rat)) = N3.frac (1872909276847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-326113978705 : Int) * 1099511627776 * (1872909276847 : Int) = (-326113978705 : Int) * 1099511627776 * (1872909276847 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082F02LogDown - (1 : Rat)) / (q11EdgeS004G006082F02LogDown + (1 : Rat))) = N3.frac (-326113978705) (1872909276847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082F02LogDown = ((q11EdgeS004G006082F02LogDown - (1 : Rat)) / (q11EdgeS004G006082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082F02LogDown = N3.frac (-326113978705) (1872909276847) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt23 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-326113978705 : Int) * 1872909276847 = (-326113978705 : Int) * 1872909276847 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082F02LogDown = q11EdgeS004G006082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082F02LogH0 : Rat := ((53119060959453136704693050588409626885621157372819383181467441116593753256904006598985738243742054182637590099398230404144676 : Rat) / 52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851)
def q11EdgeS004G006082F02LogH1 : Rat := ((5089196008878397564870654241129547399002701917002714806009862617816937581610783261668384648575174593 : Rat) / 14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139)
def q11EdgeS004G006082F02LogH2 : Rat := ((4367799722931558360670237690121003449509077193433590317069240772544529224096 : Rat) / 21365135115569137053188323411870881103415327870209054651134680379815288259855)
def q11EdgeS004G006082F02LogH3 : Rat := ((178227378130304953386786359400897795173589897832217 : Rat) / 1218153893823846662450187303868235479844730311862819)
def q11EdgeS004G006082F02LogH4 : Rat := ((39542833696256324134168724 : Rat) / 347271126770655696535879491)
def q11EdgeS004G006082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082F02LogP1 : Rat := ((106350327106805193477025 : Rat) / 3507789159299552490261409)
def q11EdgeS004G006082F02LogP2 : Rat := ((11310392075724463514567100828014743609202850625 : Rat) / 12304584786099461236870578826951873533785154665281)
def q11EdgeS004G006082F02LogP3 : Rat := ((1202863896959514070622542156918598467082829143811064482333285444390625 : Rat) / 43161889122361893036744087700749254754374399737796070002292283595586440929)
def q11EdgeS004G006082F02LogP4 : Rat := ((127924968906610738413097615905746704115002982499816881365182699892807961381641959626062890625 : Rat) / 151402806758310324239998825507891325065103776576455848676644394888410149860213383663958519146808961)
def q11EdgeS004G006082F02LogP5 : Rat := ((13604862288345935546557359719255955247963849564386412045235248754184581216679705246822120073371595028963666025390625 : Rat) / 531089124234325976323861536419996008340734210734693572405902442864906918705301339798425872361543020917204831353511073686049)
def q11EdgeS004G006082F02LogP6 : Rat := ((1446881554608628483432367660313338231800404122087516337274719500454176510223982798699698773592918690312809548705473330005156389277587890625 : Rat) / 1862948672611061905136075337027610357675580852978121976270511314988266270504870508376366565583727023367170445030298831489292761867310432473206383041)
theorem q11EdgeS004G006082F02LogH6_exact : hsum (q11EdgeS004G006082F02LogY ^ 2) 6 0 = q11EdgeS004G006082F02LogH6 := by
  have hBridge1 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt2 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge6 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge8 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082F02LogH5_exact : hsum (q11EdgeS004G006082F02LogY ^ 2) 5 1 = q11EdgeS004G006082F02LogH5 := by
  have hBridge1 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt2 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge6 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge8 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106350327106805193477025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3507789159299552490261409 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH6)) = q11EdgeS004G006082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F02LogY ^ 2) 5 0 q11EdgeS004G006082F02LogH6 q11EdgeS004G006082F02LogH5 q11EdgeS004G006082F02LogH6_exact hBridge32
theorem q11EdgeS004G006082F02LogH4_exact : hsum (q11EdgeS004G006082F02LogY ^ 2) 4 2 = q11EdgeS004G006082F02LogH4 := by
  have hBridge1 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt2 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge6 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge8 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F02LogH4 = N3.frac (39542833696256324134168724) (347271126770655696535879491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38585680752295077392875499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106350327106805193477025 : Int) * (1 : Int) * (38585680752295077392875499 : Int) = (106350327106805193477025 : Int) * 3507789159299552490261409 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH5) = N3.frac (106350327106805193477025) (38585680752295077392875499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38585680752295077392875499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (347271126770655696535879491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38585680752295077392875499 + (106350327106805193477025 : Int) * 9) * (347271126770655696535879491 : Int) = (39542833696256324134168724 : Int) * 9 * 38585680752295077392875499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH5)) = N3.frac (39542833696256324134168724) (347271126770655696535879491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (347271126770655696535879491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347271126770655696535879491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39542833696256324134168724 : Int) * 347271126770655696535879491 = (39542833696256324134168724 : Int) * 347271126770655696535879491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH5)) = q11EdgeS004G006082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F02LogY ^ 2) 4 1 q11EdgeS004G006082F02LogH5 q11EdgeS004G006082F02LogH4 q11EdgeS004G006082F02LogH5_exact hBridge32
theorem q11EdgeS004G006082F02LogH3_exact : hsum (q11EdgeS004G006082F02LogY ^ 2) 3 3 = q11EdgeS004G006082F02LogH3 := by
  have hBridge1 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt2 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge6 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge8 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F02LogH3 = N3.frac (178227378130304953386786359400897795173589897832217) (1218153893823846662450187303868235479844730311862819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F02LogH4 = N3.frac (39542833696256324134168724) (347271126770655696535879491) := rfl
  have hInt19 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (347271126770655696535879491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1218153893823846662450187303868235479844730311862819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106350327106805193477025 : Int) * (39542833696256324134168724 : Int) * (1218153893823846662450187303868235479844730311862819 : Int) = (4205393298326858751045315991149869481485567566100 : Int) * 3507789159299552490261409 * 347271126770655696535879491 := rfl
  have hBridge23 : ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH4) = N3.frac (4205393298326858751045315991149869481485567566100) (1218153893823846662450187303868235479844730311862819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1218153893823846662450187303868235479844730311862819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1218153893823846662450187303868235479844730311862819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1218153893823846662450187303868235479844730311862819 + (4205393298326858751045315991149869481485567566100 : Int) * 7) * (1218153893823846662450187303868235479844730311862819 : Int) = (178227378130304953386786359400897795173589897832217 : Int) * 7 * 1218153893823846662450187303868235479844730311862819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH4)) = N3.frac (178227378130304953386786359400897795173589897832217) (1218153893823846662450187303868235479844730311862819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1218153893823846662450187303868235479844730311862819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1218153893823846662450187303868235479844730311862819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178227378130304953386786359400897795173589897832217 : Int) * 1218153893823846662450187303868235479844730311862819 = (178227378130304953386786359400897795173589897832217 : Int) * 1218153893823846662450187303868235479844730311862819 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH4)) = q11EdgeS004G006082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F02LogY ^ 2) 3 2 q11EdgeS004G006082F02LogH4 q11EdgeS004G006082F02LogH3 q11EdgeS004G006082F02LogH4_exact hBridge32
theorem q11EdgeS004G006082F02LogH2_exact : hsum (q11EdgeS004G006082F02LogY ^ 2) 2 4 = q11EdgeS004G006082F02LogH2 := by
  have hBridge1 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt2 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge6 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge8 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F02LogH2 = N3.frac (4367799722931558360670237690121003449509077193433590317069240772544529224096) (21365135115569137053188323411870881103415327870209054651134680379815288259855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F02LogH3 = N3.frac (178227378130304953386786359400897795173589897832217) (1218153893823846662450187303868235479844730311862819) := rfl
  have hInt19 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1218153893823846662450187303868235479844730311862819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4273027023113827410637664682374176220683065574041810930226936075963057651971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106350327106805193477025 : Int) * (178227378130304953386786359400897795173589897832217 : Int) * (4273027023113827410637664682374176220683065574041810930226936075963057651971 : Int) = (18954539963546190006514601549365445765202323878355877368460939316294314425 : Int) * 3507789159299552490261409 * 1218153893823846662450187303868235479844730311862819 := rfl
  have hBridge23 : ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH3) = N3.frac (18954539963546190006514601549365445765202323878355877368460939316294314425) (4273027023113827410637664682374176220683065574041810930226936075963057651971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4273027023113827410637664682374176220683065574041810930226936075963057651971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21365135115569137053188323411870881103415327870209054651134680379815288259855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4273027023113827410637664682374176220683065574041810930226936075963057651971 + (18954539963546190006514601549365445765202323878355877368460939316294314425 : Int) * 5) * (21365135115569137053188323411870881103415327870209054651134680379815288259855 : Int) = (4367799722931558360670237690121003449509077193433590317069240772544529224096 : Int) * 5 * 4273027023113827410637664682374176220683065574041810930226936075963057651971 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH3)) = N3.frac (4367799722931558360670237690121003449509077193433590317069240772544529224096) (21365135115569137053188323411870881103415327870209054651134680379815288259855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21365135115569137053188323411870881103415327870209054651134680379815288259855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21365135115569137053188323411870881103415327870209054651134680379815288259855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4367799722931558360670237690121003449509077193433590317069240772544529224096 : Int) * 21365135115569137053188323411870881103415327870209054651134680379815288259855 = (4367799722931558360670237690121003449509077193433590317069240772544529224096 : Int) * 21365135115569137053188323411870881103415327870209054651134680379815288259855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH3)) = q11EdgeS004G006082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F02LogY ^ 2) 2 3 q11EdgeS004G006082F02LogH3 q11EdgeS004G006082F02LogH2 q11EdgeS004G006082F02LogH3_exact hBridge32
theorem q11EdgeS004G006082F02LogH1_exact : hsum (q11EdgeS004G006082F02LogY ^ 2) 1 5 = q11EdgeS004G006082F02LogH1 := by
  have hBridge1 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt2 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge6 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge8 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F02LogH1 = N3.frac (5089196008878397564870654241129547399002701917002714806009862617816937581610783261668384648575174593) (14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F02LogH2 = N3.frac (4367799722931558360670237690121003449509077193433590317069240772544529224096) (21365135115569137053188323411870881103415327870209054651134680379815288259855) := rfl
  have hInt19 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21365135115569137053188323411870881103415327870209054651134680379815288259855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106350327106805193477025 : Int) * (4367799722931558360670237690121003449509077193433590317069240772544529224096 : Int) * (14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139 : Int) = (92903385854156864950692999369133671854277289979671799680597586499402636223741600757753516730478880 : Int) * 3507789159299552490261409 * 21365135115569137053188323411870881103415327870209054651134680379815288259855 := rfl
  have hBridge23 : ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH2) = N3.frac (92903385854156864950692999369133671854277289979671799680597586499402636223741600757753516730478880) (14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139 + (92903385854156864950692999369133671854277289979671799680597586499402636223741600757753516730478880 : Int) * 3) * (14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139 : Int) = (5089196008878397564870654241129547399002701917002714806009862617816937581610783261668384648575174593 : Int) * 3 * 14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH2)) = N3.frac (5089196008878397564870654241129547399002701917002714806009862617816937581610783261668384648575174593) (14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5089196008878397564870654241129547399002701917002714806009862617816937581610783261668384648575174593 : Int) * 14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139 = (5089196008878397564870654241129547399002701917002714806009862617816937581610783261668384648575174593 : Int) * 14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH2)) = q11EdgeS004G006082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F02LogY ^ 2) 1 4 q11EdgeS004G006082F02LogH2 q11EdgeS004G006082F02LogH1 q11EdgeS004G006082F02LogH2_exact hBridge32
theorem q11EdgeS004G006082F02LogH0_exact : hsum (q11EdgeS004G006082F02LogY ^ 2) 0 6 = q11EdgeS004G006082F02LogH0 := by
  have hBridge1 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt2 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge6 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge8 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F02LogH0 = N3.frac (53119060959453136704693050588409626885621157372819383181467441116593753256904006598985738243742054182637590099398230404144676) (52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F02LogH1 = N3.frac (5089196008878397564870654241129547399002701917002714806009862617816937581610783261668384648575174593) (14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139) := rfl
  have hInt19 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106350327106805193477025 : Int) * (5089196008878397564870654241129547399002701917002714806009862617816937581610783261668384648575174593 : Int) * (52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851 : Int) = (541237660254865048630758482830022059888470510084719513283099272967968305079173958941576879949295111834311795400634109225825 : Int) * 3507789159299552490261409 * 14988877869072722099759883725281241181445273881069129018987795093952604836161124982731893395534087139 := rfl
  have hBridge23 : ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH1) = N3.frac (541237660254865048630758482830022059888470510084719513283099272967968305079173958941576879949295111834311795400634109225825) (52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851 + (541237660254865048630758482830022059888470510084719513283099272967968305079173958941576879949295111834311795400634109225825 : Int) * 1) * (52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851 : Int) = (53119060959453136704693050588409626885621157372819383181467441116593753256904006598985738243742054182637590099398230404144676 : Int) * 1 * 52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH1)) = N3.frac (53119060959453136704693050588409626885621157372819383181467441116593753256904006598985738243742054182637590099398230404144676) (52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53119060959453136704693050588409626885621157372819383181467441116593753256904006598985738243742054182637590099398230404144676 : Int) * 52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851 = (53119060959453136704693050588409626885621157372819383181467441116593753256904006598985738243742054182637590099398230404144676 : Int) * 52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082F02LogY ^ 2) * q11EdgeS004G006082F02LogH1)) = q11EdgeS004G006082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F02LogY ^ 2) 0 5 q11EdgeS004G006082F02LogH1 q11EdgeS004G006082F02LogH0 q11EdgeS004G006082F02LogH1_exact hBridge32
theorem q11EdgeS004G006082F02LogP0_exact : (q11EdgeS004G006082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082F02LogP0 := by
  have hBridge1 : q11EdgeS004G006082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082F02LogP1_exact : (q11EdgeS004G006082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082F02LogP1 := by
  have hBridge1 : q11EdgeS004G006082F02LogP1 = N3.frac (106350327106805193477025) (3507789159299552490261409) := rfl
  have hBridge2 : q11EdgeS004G006082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt4 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge8 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge10 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (106350327106805193477025 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1 * 3507789159299552490261409 := rfl
  have hBridge15 : (q11EdgeS004G006082F02LogP0 * (q11EdgeS004G006082F02LogY ^ 2)) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106350327106805193477025 : Int) * 3507789159299552490261409 = (106350327106805193477025 : Int) * 3507789159299552490261409 := rfl
  have hBridge19 : (q11EdgeS004G006082F02LogP0 * (q11EdgeS004G006082F02LogY ^ 2)) = q11EdgeS004G006082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F02LogY ^ 2) 0 q11EdgeS004G006082F02LogP0 q11EdgeS004G006082F02LogP1 q11EdgeS004G006082F02LogP0_exact hBridge19
theorem q11EdgeS004G006082F02LogP2_exact : (q11EdgeS004G006082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082F02LogP2 := by
  have hBridge1 : q11EdgeS004G006082F02LogP2 = N3.frac (11310392075724463514567100828014743609202850625) (12304584786099461236870578826951873533785154665281) := rfl
  have hBridge2 : q11EdgeS004G006082F02LogP1 = N3.frac (106350327106805193477025) (3507789159299552490261409) := rfl
  have hBridge3 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt4 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge8 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge10 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge9.trans hBridge8
  have hInt11 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12304584786099461236870578826951873533785154665281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106350327106805193477025 : Int) * (106350327106805193477025 : Int) * (12304584786099461236870578826951873533785154665281 : Int) = (11310392075724463514567100828014743609202850625 : Int) * 3507789159299552490261409 * 3507789159299552490261409 := rfl
  have hBridge15 : (q11EdgeS004G006082F02LogP1 * (q11EdgeS004G006082F02LogY ^ 2)) = N3.frac (11310392075724463514567100828014743609202850625) (12304584786099461236870578826951873533785154665281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12304584786099461236870578826951873533785154665281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12304584786099461236870578826951873533785154665281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11310392075724463514567100828014743609202850625 : Int) * 12304584786099461236870578826951873533785154665281 = (11310392075724463514567100828014743609202850625 : Int) * 12304584786099461236870578826951873533785154665281 := rfl
  have hBridge19 : (q11EdgeS004G006082F02LogP1 * (q11EdgeS004G006082F02LogY ^ 2)) = q11EdgeS004G006082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F02LogY ^ 2) 1 q11EdgeS004G006082F02LogP1 q11EdgeS004G006082F02LogP2 q11EdgeS004G006082F02LogP1_exact hBridge19
theorem q11EdgeS004G006082F02LogP3_exact : (q11EdgeS004G006082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082F02LogP3 := by
  have hBridge1 : q11EdgeS004G006082F02LogP3 = N3.frac (1202863896959514070622542156918598467082829143811064482333285444390625) (43161889122361893036744087700749254754374399737796070002292283595586440929) := rfl
  have hBridge2 : q11EdgeS004G006082F02LogP2 = N3.frac (11310392075724463514567100828014743609202850625) (12304584786099461236870578826951873533785154665281) := rfl
  have hBridge3 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt4 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge8 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge10 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge9.trans hBridge8
  have hInt11 : (12304584786099461236870578826951873533785154665281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43161889122361893036744087700749254754374399737796070002292283595586440929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11310392075724463514567100828014743609202850625 : Int) * (106350327106805193477025 : Int) * (43161889122361893036744087700749254754374399737796070002292283595586440929 : Int) = (1202863896959514070622542156918598467082829143811064482333285444390625 : Int) * 12304584786099461236870578826951873533785154665281 * 3507789159299552490261409 := rfl
  have hBridge15 : (q11EdgeS004G006082F02LogP2 * (q11EdgeS004G006082F02LogY ^ 2)) = N3.frac (1202863896959514070622542156918598467082829143811064482333285444390625) (43161889122361893036744087700749254754374399737796070002292283595586440929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43161889122361893036744087700749254754374399737796070002292283595586440929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43161889122361893036744087700749254754374399737796070002292283595586440929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1202863896959514070622542156918598467082829143811064482333285444390625 : Int) * 43161889122361893036744087700749254754374399737796070002292283595586440929 = (1202863896959514070622542156918598467082829143811064482333285444390625 : Int) * 43161889122361893036744087700749254754374399737796070002292283595586440929 := rfl
  have hBridge19 : (q11EdgeS004G006082F02LogP2 * (q11EdgeS004G006082F02LogY ^ 2)) = q11EdgeS004G006082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F02LogY ^ 2) 2 q11EdgeS004G006082F02LogP2 q11EdgeS004G006082F02LogP3 q11EdgeS004G006082F02LogP2_exact hBridge19
theorem q11EdgeS004G006082F02LogP4_exact : (q11EdgeS004G006082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082F02LogP4 := by
  have hBridge1 : q11EdgeS004G006082F02LogP4 = N3.frac (127924968906610738413097615905746704115002982499816881365182699892807961381641959626062890625) (151402806758310324239998825507891325065103776576455848676644394888410149860213383663958519146808961) := rfl
  have hBridge2 : q11EdgeS004G006082F02LogP3 = N3.frac (1202863896959514070622542156918598467082829143811064482333285444390625) (43161889122361893036744087700749254754374399737796070002292283595586440929) := rfl
  have hBridge3 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt4 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge8 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge10 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge9.trans hBridge8
  have hInt11 : (43161889122361893036744087700749254754374399737796070002292283595586440929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (151402806758310324239998825507891325065103776576455848676644394888410149860213383663958519146808961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1202863896959514070622542156918598467082829143811064482333285444390625 : Int) * (106350327106805193477025 : Int) * (151402806758310324239998825507891325065103776576455848676644394888410149860213383663958519146808961 : Int) = (127924968906610738413097615905746704115002982499816881365182699892807961381641959626062890625 : Int) * 43161889122361893036744087700749254754374399737796070002292283595586440929 * 3507789159299552490261409 := rfl
  have hBridge15 : (q11EdgeS004G006082F02LogP3 * (q11EdgeS004G006082F02LogY ^ 2)) = N3.frac (127924968906610738413097615905746704115002982499816881365182699892807961381641959626062890625) (151402806758310324239998825507891325065103776576455848676644394888410149860213383663958519146808961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (151402806758310324239998825507891325065103776576455848676644394888410149860213383663958519146808961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (151402806758310324239998825507891325065103776576455848676644394888410149860213383663958519146808961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127924968906610738413097615905746704115002982499816881365182699892807961381641959626062890625 : Int) * 151402806758310324239998825507891325065103776576455848676644394888410149860213383663958519146808961 = (127924968906610738413097615905746704115002982499816881365182699892807961381641959626062890625 : Int) * 151402806758310324239998825507891325065103776576455848676644394888410149860213383663958519146808961 := rfl
  have hBridge19 : (q11EdgeS004G006082F02LogP3 * (q11EdgeS004G006082F02LogY ^ 2)) = q11EdgeS004G006082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F02LogY ^ 2) 3 q11EdgeS004G006082F02LogP3 q11EdgeS004G006082F02LogP4 q11EdgeS004G006082F02LogP3_exact hBridge19
theorem q11EdgeS004G006082F02LogP5_exact : (q11EdgeS004G006082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082F02LogP5 := by
  have hBridge1 : q11EdgeS004G006082F02LogP5 = N3.frac (13604862288345935546557359719255955247963849564386412045235248754184581216679705246822120073371595028963666025390625) (531089124234325976323861536419996008340734210734693572405902442864906918705301339798425872361543020917204831353511073686049) := rfl
  have hBridge2 : q11EdgeS004G006082F02LogP4 = N3.frac (127924968906610738413097615905746704115002982499816881365182699892807961381641959626062890625) (151402806758310324239998825507891325065103776576455848676644394888410149860213383663958519146808961) := rfl
  have hBridge3 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt4 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge8 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge10 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge9.trans hBridge8
  have hInt11 : (151402806758310324239998825507891325065103776576455848676644394888410149860213383663958519146808961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (531089124234325976323861536419996008340734210734693572405902442864906918705301339798425872361543020917204831353511073686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127924968906610738413097615905746704115002982499816881365182699892807961381641959626062890625 : Int) * (106350327106805193477025 : Int) * (531089124234325976323861536419996008340734210734693572405902442864906918705301339798425872361543020917204831353511073686049 : Int) = (13604862288345935546557359719255955247963849564386412045235248754184581216679705246822120073371595028963666025390625 : Int) * 151402806758310324239998825507891325065103776576455848676644394888410149860213383663958519146808961 * 3507789159299552490261409 := rfl
  have hBridge15 : (q11EdgeS004G006082F02LogP4 * (q11EdgeS004G006082F02LogY ^ 2)) = N3.frac (13604862288345935546557359719255955247963849564386412045235248754184581216679705246822120073371595028963666025390625) (531089124234325976323861536419996008340734210734693572405902442864906918705301339798425872361543020917204831353511073686049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (531089124234325976323861536419996008340734210734693572405902442864906918705301339798425872361543020917204831353511073686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (531089124234325976323861536419996008340734210734693572405902442864906918705301339798425872361543020917204831353511073686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13604862288345935546557359719255955247963849564386412045235248754184581216679705246822120073371595028963666025390625 : Int) * 531089124234325976323861536419996008340734210734693572405902442864906918705301339798425872361543020917204831353511073686049 = (13604862288345935546557359719255955247963849564386412045235248754184581216679705246822120073371595028963666025390625 : Int) * 531089124234325976323861536419996008340734210734693572405902442864906918705301339798425872361543020917204831353511073686049 := rfl
  have hBridge19 : (q11EdgeS004G006082F02LogP4 * (q11EdgeS004G006082F02LogY ^ 2)) = q11EdgeS004G006082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F02LogY ^ 2) 4 q11EdgeS004G006082F02LogP4 q11EdgeS004G006082F02LogP5 q11EdgeS004G006082F02LogP4_exact hBridge19
theorem q11EdgeS004G006082F02LogP6_exact : (q11EdgeS004G006082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082F02LogP6 := by
  have hBridge1 : q11EdgeS004G006082F02LogP6 = N3.frac (1446881554608628483432367660313338231800404122087516337274719500454176510223982798699698773592918690312809548705473330005156389277587890625) (1862948672611061905136075337027610357675580852978121976270511314988266270504870508376366565583727023367170445030298831489292761867310432473206383041) := rfl
  have hBridge2 : q11EdgeS004G006082F02LogP5 = N3.frac (13604862288345935546557359719255955247963849564386412045235248754184581216679705246822120073371595028963666025390625) (531089124234325976323861536419996008340734210734693572405902442864906918705301339798425872361543020917204831353511073686049) := rfl
  have hBridge3 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hInt4 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge8 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge10 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge9.trans hBridge8
  have hInt11 : (531089124234325976323861536419996008340734210734693572405902442864906918705301339798425872361543020917204831353511073686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1862948672611061905136075337027610357675580852978121976270511314988266270504870508376366565583727023367170445030298831489292761867310432473206383041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13604862288345935546557359719255955247963849564386412045235248754184581216679705246822120073371595028963666025390625 : Int) * (106350327106805193477025 : Int) * (1862948672611061905136075337027610357675580852978121976270511314988266270504870508376366565583727023367170445030298831489292761867310432473206383041 : Int) = (1446881554608628483432367660313338231800404122087516337274719500454176510223982798699698773592918690312809548705473330005156389277587890625 : Int) * 531089124234325976323861536419996008340734210734693572405902442864906918705301339798425872361543020917204831353511073686049 * 3507789159299552490261409 := rfl
  have hBridge15 : (q11EdgeS004G006082F02LogP5 * (q11EdgeS004G006082F02LogY ^ 2)) = N3.frac (1446881554608628483432367660313338231800404122087516337274719500454176510223982798699698773592918690312809548705473330005156389277587890625) (1862948672611061905136075337027610357675580852978121976270511314988266270504870508376366565583727023367170445030298831489292761867310432473206383041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1862948672611061905136075337027610357675580852978121976270511314988266270504870508376366565583727023367170445030298831489292761867310432473206383041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1862948672611061905136075337027610357675580852978121976270511314988266270504870508376366565583727023367170445030298831489292761867310432473206383041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1446881554608628483432367660313338231800404122087516337274719500454176510223982798699698773592918690312809548705473330005156389277587890625 : Int) * 1862948672611061905136075337027610357675580852978121976270511314988266270504870508376366565583727023367170445030298831489292761867310432473206383041 = (1446881554608628483432367660313338231800404122087516337274719500454176510223982798699698773592918690312809548705473330005156389277587890625 : Int) * 1862948672611061905136075337027610357675580852978121976270511314988266270504870508376366565583727023367170445030298831489292761867310432473206383041 := rfl
  have hBridge19 : (q11EdgeS004G006082F02LogP5 * (q11EdgeS004G006082F02LogY ^ 2)) = q11EdgeS004G006082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F02LogY ^ 2) 5 q11EdgeS004G006082F02LogP5 q11EdgeS004G006082F02LogP6 q11EdgeS004G006082F02LogP5_exact hBridge19
def q11EdgeS004G006082F02LogPositive : QI := ⟨((1711888948037 : Rat) / 549755813888), ((1711888948345 : Rat) / 549755813888)⟩
theorem q11EdgeS004G006082F02LogPositive_exact : logPos q11EdgeS004G006082F02LogArgument q11EdgeS004G006082F02LogK = q11EdgeS004G006082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082F02LogArgument q11EdgeS004G006082F02LogK q11EdgeS004G006082F02LogDown q11EdgeS004G006082F02LogUp q11EdgeS004G006082F02LogY q11EdgeS004G006082F02LogH0 q11EdgeS004G006082F02LogP6 q11EdgeS004G006082F02LogPositive
    q11EdgeS004G006082F02LogDown_exact q11EdgeS004G006082F02LogUp_exact q11EdgeS004G006082F02LogY_exact q11EdgeS004G006082F02LogH0_exact q11EdgeS004G006082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F02LogDown = N3.frac (773397649071) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082F02LogUp = N3.frac (48337353067) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G006082F02LogY = N3.frac (-326113978705) (1872909276847) := rfl
  have hBridge7 : q11EdgeS004G006082F02LogH0 = N3.frac (53119060959453136704693050588409626885621157372819383181467441116593753256904006598985738243742054182637590099398230404144676) (52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851) := rfl
  have hBridge8 : q11EdgeS004G006082F02LogP6 = N3.frac (1446881554608628483432367660313338231800404122087516337274719500454176510223982798699698773592918690312809548705473330005156389277587890625) (1862948672611061905136075337027610357675580852978121976270511314988266270504870508376366565583727023367170445030298831489292761867310432473206383041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (773397649071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773397649070 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1872909276847 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1872909276846 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-326113978705 : Int) * 1 < (0 : Int) * 1872909276847 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326113978704 rfl
  have hBridge16 : q11EdgeS004G006082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G006082F02LogY) = N3.frac (326113978705) (1872909276847) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-326113978705) (1872909276847))
  have hInt18 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-326113978705 : Int) * (53119060959453136704693050588409626885621157372819383181467441116593753256904006598985738243742054182637590099398230404144676 : Int) * (98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797 : Int) = (-17322868314560697091759723373150104781994453586177074072652308242947696671758017602250814516218400357229631238407673343331920412803124580 : Int) * 1872909276847 * 52577823299198271656062292105579604825732686862734663668184341843625784951824832640044161363792759070803278303997596294918851 := rfl
  have hBridge22 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogH0) = N3.frac (-17322868314560697091759723373150104781994453586177074072652308242947696671758017602250814516218400357229631238407673343331920412803124580) (98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17322868314560697091759723373150104781994453586177074072652308242947696671758017602250814516218400357229631238407673343331920412803124580 : Int) * (98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797 : Int) = (-34645736629121394183519446746300209563988907172354148145304616485895393343516035204501629032436800714459262476815346686663840825606249160 : Int) * 1 * 98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogH0)) = N3.frac (-34645736629121394183519446746300209563988907172354148145304616485895393343516035204501629032436800714459262476815346686663840825606249160) (98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1862948672611061905136075337027610357675580852978121976270511314988266270504870508376366565583727023367170445030298831489292761867310432473206383041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3489133851223062508041156974604093517466659151181933856888961841005604812981558709434557960452807177765659069162288149488920418652375759452251792564703794751727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (326113978705 : Int) * (1446881554608628483432367660313338231800404122087516337274719500454176510223982798699698773592918690312809548705473330005156389277587890625 : Int) * (3489133851223062508041156974604093517466659151181933856888961841005604812981558709434557960452807177765659069162288149488920418652375759452251792564703794751727 : Int) = (471848300488295563855319592483154657752819343680842522960347472905961556283495141195439867541395702111468062955257389858247008273065987697047119140625 : Int) * 1872909276847 * 1862948672611061905136075337027610357675580852978121976270511314988266270504870508376366565583727023367170445030298831489292761867310432473206383041 := rfl
  have hBridge32 : ((-q11EdgeS004G006082F02LogY) * q11EdgeS004G006082F02LogP6) = N3.frac (471848300488295563855319592483154657752819343680842522960347472905961556283495141195439867541395702111468062955257389858247008273065987697047119140625) (3489133851223062508041156974604093517466659151181933856888961841005604812981558709434557960452807177765659069162288149488920418652375759452251792564703794751727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1872909276847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-326113978705 : Int) * (-326113978705 : Int) * (3507789159299552490261409 : Int) = (106350327106805193477025 : Int) * 1872909276847 * 1872909276847 := rfl
  have hBridge37 : (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) = N3.frac (106350327106805193477025) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G006082F02LogY ^ 2) = (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogY) := pow_two q11EdgeS004G006082F02LogY
  have hBridge39 : (q11EdgeS004G006082F02LogY ^ 2) = N3.frac (106350327106805193477025) (3507789159299552490261409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3507789159299552490261409 - (106350327106805193477025 : Int) * 1) * (3507789159299552490261409 : Int) = (3401438832192747296784384 : Int) * 1 * 3507789159299552490261409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G006082F02LogY ^ 2)) = N3.frac (3401438832192747296784384) (3507789159299552490261409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3489133851223062508041156974604093517466659151181933856888961841005604812981558709434557960452807177765659069162288149488920418652375759452251792564703794751727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3507789159299552490261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3383349121997462097703730456727730918973438718794401720468680532033527370364226041821381659633382014133795307900665388208362191279831384550339649494114371633152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3401438832192747296784384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (471848300488295563855319592483154657752819343680842522960347472905961556283495141195439867541395702111468062955257389858247008273065987697047119140625 : Int) * 3507789159299552490261409 * (3383349121997462097703730456727730918973438718794401720468680532033527370364226041821381659633382014133795307900665388208362191279831384550339649494114371633152 : Int) = (471848300488295563855319592483154657752819343680842522960347472905961556283495141195439867541395702111468062955257389858247008273065987697047119140625 : Int) * 3489133851223062508041156974604093517466659151181933856888961841005604812981558709434557960452807177765659069162288149488920418652375759452251792564703794751727 * (3401438832192747296784384 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G006082F02LogY) * q11EdgeS004G006082F02LogP6) / ((1 : Rat) - (q11EdgeS004G006082F02LogY ^ 2))) = N3.frac (471848300488295563855319592483154657752819343680842522960347472905961556283495141195439867541395702111468062955257389858247008273065987697047119140625) (3383349121997462097703730456727730918973438718794401720468680532033527370364226041821381659633382014133795307900665388208362191279831384550339649494114371633152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3383349121997462097703730456727730918973438718794401720468680532033527370364226041821381659633382014133795307900665388208362191279831384550339649494114371633152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1691674560998731048851865228363865459486719359397200860234340266016763685182113020910690829816691007066897653950332694104181095639915692275169824747057185816576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (471848300488295563855319592483154657752819343680842522960347472905961556283495141195439867541395702111468062955257389858247008273065987697047119140625 : Int) * (1691674560998731048851865228363865459486719359397200860234340266016763685182113020910690829816691007066897653950332694104181095639915692275169824747057185816576 : Int) = (471848300488295563855319592483154657752819343680842522960347472905961556283495141195439867541395702111468062955257389858247008273065987697047119140625 : Int) * 1 * 3383349121997462097703730456727730918973438718794401720468680532033527370364226041821381659633382014133795307900665388208362191279831384550339649494114371633152 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G006082F02LogY) * q11EdgeS004G006082F02LogP6) / ((1 : Rat) - (q11EdgeS004G006082F02LogY ^ 2)))) = N3.frac (471848300488295563855319592483154657752819343680842522960347472905961556283495141195439867541395702111468062955257389858247008273065987697047119140625) (1691674560998731048851865228363865459486719359397200860234340266016763685182113020910690829816691007066897653950332694104181095639915692275169824747057185816576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G006082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G006082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G006082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G006082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((48337353067 : Int) * 1099511627776 - (773397649071 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G006082F02LogUp - q11EdgeS004G006082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (773397649071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (773397649071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (773397649071 : Int) = (1 : Int) * 1099511627776 * (773397649071 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G006082F02LogUp - q11EdgeS004G006082F02LogDown) / q11EdgeS004G006082F02LogDown) = N3.frac (1) (773397649071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1691674560998731048851865228363865459486719359397200860234340266016763685182113020910690829816691007066897653950332694104181095639915692275169824747057185816576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18608420170986041537370517512002520054353912953369209462577742926184400537003243230017599127983601077735874193453659635145992052039072615026868072217629043982336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-34645736629121394183519446746300209563988907172354148145304616485895393343516035204501629032436800714459262476815346686663840825606249160 : Int) * 1691674560998731048851865228363865459486719359397200860234340266016763685182113020910690829816691007066897653950332694104181095639915692275169824747057185816576 - (471848300488295563855319592483154657752819343680842522960347472905961556283495141195439867541395702111468062955257389858247008273065987697047119140625 : Int) * 98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797) * (18608420170986041537370517512002520054353912953369209462577742926184400537003243230017599127983601077735874193453659635145992052039072615026868072217629043982336 : Int) = (-6546964112980118210825075961005284512853631167927171712035159083500638161483895622605257071419732949480473539131816378604040156121571497130032716247774060608955 : Int) * 98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797 * 1691674560998731048851865228363865459486719359397200860234340266016763685182113020910690829816691007066897653950332694104181095639915692275169824747057185816576 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F02LogY) * q11EdgeS004G006082F02LogP6) / ((1 : Rat) - (q11EdgeS004G006082F02LogY ^ 2))))) = N3.frac (-6546964112980118210825075961005284512853631167927171712035159083500638161483895622605257071419732949480473539131816378604040156121571497130032716247774060608955) (18608420170986041537370517512002520054353912953369209462577742926184400537003243230017599127983601077735874193453659635145992052039072615026868072217629043982336) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G006082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18608420170986041537370517512002520054353912953369209462577742926184400537003243230017599127983601077735874193453659635145992052039072615026868072217629043982336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1774637238596538690316249610138179784236327452980919786699079792612495473575901339532623207853660686276996058793416942133521275714785825255095298024905113600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6546964112980118210825075961005284512853631167927171712035159083500638161483895622605257071419732949480473539131816378604040156121571497130032716247774060608955 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 18608420170986041537370517512002520054353912953369209462577742926184400537003243230017599127983601077735874193453659635145992052039072615026868072217629043982336) * (1774637238596538690316249610138179784236327452980919786699079792612495473575901339532623207853660686276996058793416942133521275714785825255095298024905113600000000000000000000 : Int) = (5526056839751132230391763072497870837607289960444857665112997297531755592888503895335522060400514902809016305434953740174703601933387747307555182664433513864040262511870876981 : Int) * 18608420170986041537370517512002520054353912953369209462577742926184400537003243230017599127983601077735874193453659635145992052039072615026868072217629043982336 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F02LogY) * q11EdgeS004G006082F02LogP6) / ((1 : Rat) - (q11EdgeS004G006082F02LogY ^ 2))))) + ((q11EdgeS004G006082F02LogK : Rat) * L2.lo)) = N3.frac (5526056839751132230391763072497870837607289960444857665112997297531755592888503895335522060400514902809016305434953740174703601933387747307555182664433513864040262511870876981) (1774637238596538690316249610138179784236327452980919786699079792612495473575901339532623207853660686276996058793416942133521275714785825255095298024905113600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1691674560998731048851865228363865459486719359397200860234340266016763685182113020910690829816691007066897653950332694104181095639915692275169824747057185816576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18608420170986041537370517512002520054353912953369209462577742926184400537003243230017599127983601077735874193453659635145992052039072615026868072217629043982336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-34645736629121394183519446746300209563988907172354148145304616485895393343516035204501629032436800714459262476815346686663840825606249160 : Int) * 1691674560998731048851865228363865459486719359397200860234340266016763685182113020910690829816691007066897653950332694104181095639915692275169824747057185816576 + (471848300488295563855319592483154657752819343680842522960347472905961556283495141195439867541395702111468062955257389858247008273065987697047119140625 : Int) * 98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797) * (18608420170986041537370517512002520054353912953369209462577742926184400537003243230017599127983601077735874193453659635145992052039072615026868072217629043982336 : Int) = (-6546964102599455600082573556188253478224228697365146151056623578372993757552741384368363965120055863569768092679518993588377579240137315122580986912737439515205 : Int) * 98473493013490782682227884611046374647955038009014676083618900043833811650604982032881912114005673680473067639737022705942711766958142797 * 1691674560998731048851865228363865459486719359397200860234340266016763685182113020910690829816691007066897653950332694104181095639915692275169824747057185816576 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F02LogY) * q11EdgeS004G006082F02LogP6) / ((1 : Rat) - (q11EdgeS004G006082F02LogY ^ 2))))) = N3.frac (-6546964102599455600082573556188253478224228697365146151056623578372993757552741384368363965120055863569768092679518993588377579240137315122580986912737439515205) (18608420170986041537370517512002520054353912953369209462577742926184400537003243230017599127983601077735874193453659635145992052039072615026868072217629043982336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18608420170986041537370517512002520054353912953369209462577742926184400537003243230017599127983601077735874193453659635145992052039072615026868072217629043982336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (773397649071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6202806723662013845790172504000840018117970984456403154192580975394800179001081076672533042661200359245291397817886545048664017346357538342289357405876347994112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6546964102599455600082573556188253478224228697365146151056623578372993757552741384368363965120055863569768092679518993588377579240137315122580986912737439515205 : Int) * 773397649071 + (1 : Int) * 18608420170986041537370517512002520054353912953369209462577742926184400537003243230017599127983601077735874193453659635145992052039072615026868072217629043982336) * (6202806723662013845790172504000840018117970984456403154192580975394800179001081076672533042661200359245291397817886545048664017346357538342289357405876347994112 : Int) = (-2182321367525131662946335495470535703648456328749878599775100327853029534482318657604300338212600160097711012259386596121585459437380368507268348470261567280663 : Int) * 18608420170986041537370517512002520054353912953369209462577742926184400537003243230017599127983601077735874193453659635145992052039072615026868072217629043982336 * 773397649071 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F02LogY) * q11EdgeS004G006082F02LogP6) / ((1 : Rat) - (q11EdgeS004G006082F02LogY ^ 2))))) + ((q11EdgeS004G006082F02LogUp - q11EdgeS004G006082F02LogDown) / q11EdgeS004G006082F02LogDown)) = N3.frac (-2182321367525131662946335495470535703648456328749878599775100327853029534482318657604300338212600160097711012259386596121585459437380368507268348470261567280663) (6202806723662013845790172504000840018117970984456403154192580975394800179001081076672533042661200359245291397817886545048664017346357538342289357405876347994112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G006082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6202806723662013845790172504000840018117970984456403154192580975394800179001081076672533042661200359245291397817886545048664017346357538342289357405876347994112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (591545746198846230105416536712726594745442484326973262233026597537498491191967113177541069284553562092332019597805647377840425238261941751698432674968371200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2182321367525131662946335495470535703648456328749878599775100327853029534482318657604300338212600160097711012259386596121585459437380368507268348470261567280663 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6202806723662013845790172504000840018117970984456403154192580975394800179001081076672533042661200359245291397817886545048664017346357538342289357405876347994112) * (591545746198846230105416536712726594745442484326973262233026597537498491191967113177541069284553562092332019597805647377840425238261941751698432674968371200000000000000000000 : Int) = (1842018946914467987004338745451732690294397085344690298192243264747459956202074272472911893829735178394829410326359911797913334839685395399463255032621863180068307348809665433 : Int) * 6202806723662013845790172504000840018117970984456403154192580975394800179001081076672533042661200359245291397817886545048664017346357538342289357405876347994112 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F02LogY) * q11EdgeS004G006082F02LogP6) / ((1 : Rat) - (q11EdgeS004G006082F02LogY ^ 2))))) + ((q11EdgeS004G006082F02LogUp - q11EdgeS004G006082F02LogDown) / q11EdgeS004G006082F02LogDown)) + ((q11EdgeS004G006082F02LogK : Rat) * L2.hi)) = N3.frac (1842018946914467987004338745451732690294397085344690298192243264747459956202074272472911893829735178394829410326359911797913334839685395399463255032621863180068307348809665433) (591545746198846230105416536712726594745442484326973262233026597537498491191967113177541069284553562092332019597805647377840425238261941751698432674968371200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1774637238596538690316249610138179784236327452980919786699079792612495473575901339532623207853660686276996058793416942133521275714785825255095298024905113600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3423777896074 : Int) * 1774637238596538690316249610138179784236327452980919786699079792612495473575901339532623207853660686276996058793416942133521275714785825255095298024905113600000000000000000000 ≤ (5526056839751132230391763072497870837607289960444857665112997297531755592888503895335522060400514902809016305434953740174703601933387747307555182664433513864040262511870876981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 835395707356346131541140859179463685207397487090083880771578505283138024473585234336353555547422677596517407373645824223619478895766374236672114686408580029498472507958624256 rfl
  have hInt115 : (5526056839751132230391763072497870837607289960444857665112997297531755592888503895335522060400514902809016305434953740174703601933387747307555182664433513864040262511870876981 : Int) * 1099511627776 < ((3423777896074 : Int)+1) * 1774637238596538690316249610138179784236327452980919786699079792612495473575901339532623207853660686276996058793416942133521275714785825255095298024905113600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 939241531240192558775108750958716099028929965890835905927501287329357449102316105196269652306238008680478651419771117909901796819019451018423183338496533570501527492041375743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F02LogY) * q11EdgeS004G006082F02LogP6) / ((1 : Rat) - (q11EdgeS004G006082F02LogY ^ 2))))) + ((q11EdgeS004G006082F02LogK : Rat) * L2.lo))) = N3.frac (3423777896074) 1099511627776 := root129_rdn_cert (3423777896074 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (591545746198846230105416536712726594745442484326973262233026597537498491191967113177541069284553562092332019597805647377840425238261941751698432674968371200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3423777896690 : Int)-1) * 591545746198846230105416536712726594745442484326973262233026597537498491191967113177541069284553562092332019597805647377840425238261941751698432674968371200000000000000000000 < (1842018946914467987004338745451732690294397085344690298192243264747459956202074272472911893829735178394829410326359911797913334839685395399463255032621863180068307348809665433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149266567322567173602515969359867602223060286215578691921523025376194826881527623378199731061347696151662922646978360425198482730933180296406839466661455158778256239789867007 rfl
  have hInt119 : (1842018946914467987004338745451732690294397085344690298192243264747459956202074272472911893829735178394829410326359911797913334839685395399463255032621863180068307348809665433 : Int) * 1099511627776 ≤ (3423777896690 : Int) * 591545746198846230105416536712726594745442484326973262233026597537498491191967113177541069284553562092332019597805647377840425238261941751698432674968371200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 442279178876279056502900567352858992522382198111394570311503572161303664310439489799341338223205865940669096950827286952641942507328761455291593208306916041221743760210132992 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F02LogY) * q11EdgeS004G006082F02LogP6) / ((1 : Rat) - (q11EdgeS004G006082F02LogY ^ 2))))) + ((q11EdgeS004G006082F02LogUp - q11EdgeS004G006082F02LogDown) / q11EdgeS004G006082F02LogDown)) + ((q11EdgeS004G006082F02LogK : Rat) * L2.hi))) = N3.frac (3423777896690) 1099511627776 := root129_rup_cert (3423777896690 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G006082F02LogPositive.lo = N3.frac (1711888948037) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G006082F02LogPositive.hi = N3.frac (1711888948345) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3423777896074 : Int) * 549755813888 = (1711888948037 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F02LogY) * q11EdgeS004G006082F02LogP6) / ((1 : Rat) - (q11EdgeS004G006082F02LogY ^ 2))))) + ((q11EdgeS004G006082F02LogK : Rat) * L2.lo))) = q11EdgeS004G006082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3423777896690 : Int) * 549755813888 = (1711888948345 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G006082F02LogY * q11EdgeS004G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F02LogY) * q11EdgeS004G006082F02LogP6) / ((1 : Rat) - (q11EdgeS004G006082F02LogY ^ 2))))) + ((q11EdgeS004G006082F02LogUp - q11EdgeS004G006082F02LogDown) / q11EdgeS004G006082F02LogDown)) + ((q11EdgeS004G006082F02LogK : Rat) * L2.hi))) = q11EdgeS004G006082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G006082F02LogValue : QI := ⟨((1711888948037 : Rat) / 549755813888), ((1711888948345 : Rat) / 549755813888)⟩
theorem q11EdgeS004G006082F02LogValue_exact : logI q11EdgeS004G006082F02LogArgument = q11EdgeS004G006082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082F02LogArgument q11EdgeS004G006082F02LogK q11EdgeS004G006082F02LogPositive q11EdgeS004G006082F02LogValue q11EdgeS004G006082F02LogK_exact q11EdgeS004G006082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F02LogArgument = N3.frac (41482377493870148242251789947039714173468921) (1842937639238312068403657790713748025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt7 : (0 : Int) * 1842937639238312068403657790713748025000000 < (41482377493870148242251789947039714173468921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41482377493870148242251789947039714173468920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082F02LogPositive.lo = N3.frac (1711888948037) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G006082F02LogPositive.hi = N3.frac (1711888948345) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G006082F02LogValue.lo = N3.frac (1711888948037) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G006082F02LogValue.hi = N3.frac (1711888948345) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1711888948037 : Int) * 549755813888 = (1711888948037 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G006082F02LogPositive.lo = q11EdgeS004G006082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1711888948345 : Int) * 549755813888 = (1711888948345 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G006082F02LogPositive.hi = q11EdgeS004G006082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082F02AtanMagnitude : Rat := ((6385717213786091556661 : Rat) / 839638707675000000000)
def q11EdgeS004G006082F02AtanReduced : Rat := ((839638707675000000000 : Rat) / 6385717213786091556661)
def q11EdgeS004G006082F02AtanRatio : Rat := ((-3027162383086091556661 : Rat) / 26382507562819366226644)
def q11EdgeS004G006082F02AtanDown : Rat := ((-126159358865 : Rat) / 1099511627776)
def q11EdgeS004G006082F02AtanUp : Rat := ((-7884959929 : Rat) / 68719476736)
def q11EdgeS004G006082F02AtanIndex : Nat := 1
theorem q11EdgeS004G006082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082F02AtanArgument = q11EdgeS004G006082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082F02AtanArgument = N3.frac (6385717213786091556661) (839638707675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (0 : Int) * 839638707675000000000 ≤ (6385717213786091556661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6385717213786091556661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082F02AtanMagnitude = N3.frac (6385717213786091556661) (839638707675000000000) := rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6385717213786091556661 : Int) * 839638707675000000000 = (6385717213786091556661 : Int) * 839638707675000000000 := rfl
  have hBridge11 : q11EdgeS004G006082F02AtanArgument = q11EdgeS004G006082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082F02AtanMagnitude = q11EdgeS004G006082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G006082F02AtanMagnitude = N3.frac (6385717213786091556661) (839638707675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (1 : Int) * 839638707675000000000 < (6385717213786091556661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5546078506111091556660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6385717213786091556661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6385717213786091556661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 839638707675000000000 * (6385717213786091556661 : Int) = (839638707675000000000 : Int) * 1 * (6385717213786091556661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082F02AtanMagnitude) = N3.frac (839638707675000000000) (6385717213786091556661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082F02AtanReduced = N3.frac (839638707675000000000) (6385717213786091556661) := rfl
  have hInt14 : (6385717213786091556661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6385717213786091556661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (839638707675000000000 : Int) * 6385717213786091556661 = (839638707675000000000 : Int) * 6385717213786091556661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082F02AtanMagnitude) = q11EdgeS004G006082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082F02AtanIndex_exact : atIdx q11EdgeS004G006082F02AtanReduced = q11EdgeS004G006082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G006082F02AtanReduced = N3.frac (839638707675000000000) (6385717213786091556661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6385717213786091556661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6385717213786091556660 rfl
  have hInt12 : (1 : Int) * 6385717213786091556661 ≤ (839638707675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331392447613908443339 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6385717213786091556661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6385717213786091556660 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (839638707675000000000 : Int) * 8 < (3 : Int) * 6385717213786091556661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12440041979958274669982 rfl
  have hBridge25 : q11EdgeS004G006082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G006082F02AtanIndex]
theorem q11EdgeS004G006082F02AtanRatio_exact : (q11EdgeS004G006082F02AtanReduced - (q11EdgeS004G006082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082F02AtanReduced * ((q11EdgeS004G006082F02AtanIndex : Rat) / 4)) = q11EdgeS004G006082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G006082F02AtanReduced = N3.frac (839638707675000000000) (6385717213786091556661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G006082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G006082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G006082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6385717213786091556661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25542868855144366226644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((839638707675000000000 : Int) * 4 - (1 : Int) * 6385717213786091556661) * (25542868855144366226644 : Int) = (-3027162383086091556661 : Int) * 6385717213786091556661 * 4 := rfl
  have hBridge16 : (q11EdgeS004G006082F02AtanReduced - ((q11EdgeS004G006082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3027162383086091556661) (25542868855144366226644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6385717213786091556661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6385717213786091556661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (839638707675000000000 : Int) * (1 : Int) * (6385717213786091556661 : Int) = (209909676918750000000 : Int) * 6385717213786091556661 * 4 := rfl
  have hBridge22 : (q11EdgeS004G006082F02AtanReduced * ((q11EdgeS004G006082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (209909676918750000000) (6385717213786091556661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6385717213786091556661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6385717213786091556661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6385717213786091556661 + (209909676918750000000 : Int) * 1) * (6385717213786091556661 : Int) = (6595626890704841556661 : Int) * 1 * 6385717213786091556661 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082F02AtanReduced * ((q11EdgeS004G006082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6595626890704841556661) (6385717213786091556661) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (25542868855144366226644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6385717213786091556661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26382507562819366226644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6595626890704841556661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3027162383086091556661 : Int) * 6385717213786091556661 * (26382507562819366226644 : Int) = (-3027162383086091556661 : Int) * 25542868855144366226644 * (6595626890704841556661 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082F02AtanReduced - ((q11EdgeS004G006082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082F02AtanReduced * ((q11EdgeS004G006082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3027162383086091556661) (26382507562819366226644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082F02AtanRatio = N3.frac (-3027162383086091556661) (26382507562819366226644) := rfl
  have hInt35 : (26382507562819366226644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (26382507562819366226644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3027162383086091556661 : Int) * 26382507562819366226644 = (-3027162383086091556661 : Int) * 26382507562819366226644 := rfl
  have hBridge38 : ((q11EdgeS004G006082F02AtanReduced - ((q11EdgeS004G006082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082F02AtanReduced * ((q11EdgeS004G006082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082F02AtanDown_exact : rdn q11EdgeS004G006082F02AtanRatio = q11EdgeS004G006082F02AtanDown := by
  have hBridge1 : q11EdgeS004G006082F02AtanRatio = N3.frac (-3027162383086091556661) (26382507562819366226644) := rfl
  have hInt2 : 0 < (26382507562819366226644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-126159358865 : Int) * 26382507562819366226644 ≤ (-3027162383086091556661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7041137148935475183124 rfl
  have hInt4 : (-3027162383086091556661 : Int) * 1099511627776 < ((-126159358865 : Int)+1) * 26382507562819366226644 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19341370413883891043519 rfl
  have hBridge5 : (rdn q11EdgeS004G006082F02AtanRatio) = N3.frac (-126159358865) 1099511627776 := root129_rdn_cert (-126159358865 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126159358865 : Int) * 1099511627776 = (-126159358865 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082F02AtanRatio) = q11EdgeS004G006082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082F02AtanUp_exact : rup q11EdgeS004G006082F02AtanRatio = q11EdgeS004G006082F02AtanUp := by
  have hBridge1 : q11EdgeS004G006082F02AtanRatio = N3.frac (-3027162383086091556661) (26382507562819366226644) := rfl
  have hInt2 : 0 < (26382507562819366226644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-126159358864 : Int)-1) * 26382507562819366226644 < (-3027162383086091556661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7041137148935475183123 rfl
  have hInt4 : (-3027162383086091556661 : Int) * 1099511627776 ≤ (-126159358864 : Int) * 26382507562819366226644 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19341370413883891043520 rfl
  have hBridge5 : (rup q11EdgeS004G006082F02AtanRatio) = N3.frac (-126159358864) 1099511627776 := root129_rup_cert (-126159358864 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082F02AtanUp = N3.frac (-7884959929) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126159358864 : Int) * 68719476736 = (-7884959929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082F02AtanRatio) = q11EdgeS004G006082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082F02AtanH0 : Rat := ((1781707371418653735228911127080096632829198454384965496208798520827961547490676967435701390925862758587369275425986526570593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G006082F02AtanH1 : Rat := ((489551652530261251056736235086997726878138894425804779348286576754453708523548865149214893480667071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G006082F02AtanH2 : Rat := ((1213027195745924220871228982884192382646234602421209849255507936920281545893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G006082F02AtanH3 : Rat := ((143223027175215340604960785878496251983954350668799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G006082F02AtanH4 : Rat := ((13154938361297870234973911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G006082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082F02AtanP1 : Rat := ((15916183829227854088225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G006082F02AtanP2 : Rat := ((253324907685774236349808486112570846083650625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G006082F02AtanP3 : Rat := ((4031965799248958829801070197338552438809995463755850150238826390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G006082F02AtanP4 : Rat := ((64173508854006038762908811665718592972799958491380619385788904356396459256354927062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G006082F02AtanP5 : Rat := ((1021397363886941432374684903836483417369222289683630676919468649476489667853302101273329345063604445592275390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G006082F02AtanP6 : Rat := ((16256748206313295375295934517470366753094007262923952378987180945667299248050245725380632074233613122817887895162767732358965087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G006082F02AtanH6_exact : hsum (-q11EdgeS004G006082F02AtanDown ^ 2) 6 0 = q11EdgeS004G006082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126159358865 : Int) * (-126159358865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02AtanDown ^ 2) = (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) := pow_two q11EdgeS004G006082F02AtanDown
  have hBridge8 : (q11EdgeS004G006082F02AtanDown ^ 2) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F02AtanDown ^ 2)) = N3.frac (-15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082F02AtanH5_exact : hsum (-q11EdgeS004G006082F02AtanDown ^ 2) 5 1 = q11EdgeS004G006082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126159358865 : Int) * (-126159358865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02AtanDown ^ 2) = (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) := pow_two q11EdgeS004G006082F02AtanDown
  have hBridge8 : (q11EdgeS004G006082F02AtanDown ^ 2) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F02AtanDown ^ 2)) = N3.frac (-15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15916183829227854088225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH6)) = q11EdgeS004G006082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F02AtanDown ^ 2) 5 0 q11EdgeS004G006082F02AtanH6 q11EdgeS004G006082F02AtanH5 q11EdgeS004G006082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2008792ffd895490 : q11EdgeS004G006082F02AtanH4 = N3.frac (13154938361297870234973911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanH4_exact : hsum (-q11EdgeS004G006082F02AtanDown ^ 2) 4 2 = q11EdgeS004G006082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126159358865 : Int) * (-126159358865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02AtanDown ^ 2) = (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) := pow_two q11EdgeS004G006082F02AtanDown
  have hBridge8 : (q11EdgeS004G006082F02AtanDown ^ 2) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F02AtanDown ^ 2)) = N3.frac (-15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F02AtanH4 = N3.frac (13154938361297870234973911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2008792ffd895490
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15916183829227854088225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15916183829227854088225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH5) = N3.frac (-15916183829227854088225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15916183829227854088225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13154938361297870234973911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH5)) = N3.frac (13154938361297870234973911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13154938361297870234973911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13154938361297870234973911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH5)) = q11EdgeS004G006082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F02AtanDown ^ 2) 4 1 q11EdgeS004G006082F02AtanH5 q11EdgeS004G006082F02AtanH4 q11EdgeS004G006082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7ea700fa45de5a2d : q11EdgeS004G006082F02AtanH3 = N3.frac (143223027175215340604960785878496251983954350668799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanH3_exact : hsum (-q11EdgeS004G006082F02AtanDown ^ 2) 3 3 = q11EdgeS004G006082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126159358865 : Int) * (-126159358865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02AtanDown ^ 2) = (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) := pow_two q11EdgeS004G006082F02AtanDown
  have hBridge8 : (q11EdgeS004G006082F02AtanDown ^ 2) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F02AtanDown ^ 2)) = N3.frac (-15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F02AtanH3 = N3.frac (143223027175215340604960785878496251983954350668799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ea700fa45de5a2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F02AtanH4 = N3.frac (13154938361297870234973911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2008792ffd895490
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15916183829227854088225 : Int) * (13154938361297870234973911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-209376417220578328172001794345109565997567297975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH4) = N3.frac (-209376417220578328172001794345109565997567297975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-209376417220578328172001794345109565997567297975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143223027175215340604960785878496251983954350668799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH4)) = N3.frac (143223027175215340604960785878496251983954350668799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143223027175215340604960785878496251983954350668799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143223027175215340604960785878496251983954350668799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH4)) = q11EdgeS004G006082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F02AtanDown ^ 2) 3 2 q11EdgeS004G006082F02AtanH4 q11EdgeS004G006082F02AtanH3 q11EdgeS004G006082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_28be3681acb6f1ad : q11EdgeS004G006082F02AtanH2 = N3.frac (1213027195745924220871228982884192382646234602421209849255507936920281545893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanH2_exact : hsum (-q11EdgeS004G006082F02AtanDown ^ 2) 2 4 = q11EdgeS004G006082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126159358865 : Int) * (-126159358865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02AtanDown ^ 2) = (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) := pow_two q11EdgeS004G006082F02AtanDown
  have hBridge8 : (q11EdgeS004G006082F02AtanDown ^ 2) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F02AtanDown ^ 2)) = N3.frac (-15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F02AtanH2 = N3.frac (1213027195745924220871228982884192382646234602421209849255507936920281545893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28be3681acb6f1ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F02AtanH3 = N3.frac (143223027175215340604960785878496251983954350668799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ea700fa45de5a2d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15916183829227854088225 : Int) * (143223027175215340604960785878496251983954350668799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2279564029099223905999237026130029764442347622718817744553032115100791775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH3) = N3.frac (-2279564029099223905999237026130029764442347622718817744553032115100791775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2279564029099223905999237026130029764442347622718817744553032115100791775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213027195745924220871228982884192382646234602421209849255507936920281545893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH3)) = N3.frac (1213027195745924220871228982884192382646234602421209849255507936920281545893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213027195745924220871228982884192382646234602421209849255507936920281545893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213027195745924220871228982884192382646234602421209849255507936920281545893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH3)) = q11EdgeS004G006082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F02AtanDown ^ 2) 2 3 q11EdgeS004G006082F02AtanH3 q11EdgeS004G006082F02AtanH2 q11EdgeS004G006082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ed6d70c798efa04e : q11EdgeS004G006082F02AtanH1 = N3.frac (489551652530261251056736235086997726878138894425804779348286576754453708523548865149214893480667071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanH1_exact : hsum (-q11EdgeS004G006082F02AtanDown ^ 2) 1 5 = q11EdgeS004G006082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126159358865 : Int) * (-126159358865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02AtanDown ^ 2) = (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) := pow_two q11EdgeS004G006082F02AtanDown
  have hBridge8 : (q11EdgeS004G006082F02AtanDown ^ 2) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F02AtanDown ^ 2)) = N3.frac (-15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F02AtanH1 = N3.frac (489551652530261251056736235086997726878138894425804779348286576754453708523548865149214893480667071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed6d70c798efa04e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F02AtanH2 = N3.frac (1213027195745924220871228982884192382646234602421209849255507936920281545893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28be3681acb6f1ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15916183829227854088225 : Int) * (1213027195745924220871228982884192382646234602421209849255507936920281545893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3861352767468977976513779038168811595085850238582010509480034652479048131779101906089348601681985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH2) = N3.frac (-3861352767468977976513779038168811595085850238582010509480034652479048131779101906089348601681985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3861352767468977976513779038168811595085850238582010509480034652479048131779101906089348601681985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489551652530261251056736235086997726878138894425804779348286576754453708523548865149214893480667071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH2)) = N3.frac (489551652530261251056736235086997726878138894425804779348286576754453708523548865149214893480667071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489551652530261251056736235086997726878138894425804779348286576754453708523548865149214893480667071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489551652530261251056736235086997726878138894425804779348286576754453708523548865149214893480667071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH2)) = q11EdgeS004G006082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F02AtanDown ^ 2) 1 4 q11EdgeS004G006082F02AtanH2 q11EdgeS004G006082F02AtanH1 q11EdgeS004G006082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_73753914536d40a6 : q11EdgeS004G006082F02AtanH0 = N3.frac (1781707371418653735228911127080096632829198454384965496208798520827961547490676967435701390925862758587369275425986526570593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanH0_exact : hsum (-q11EdgeS004G006082F02AtanDown ^ 2) 0 6 = q11EdgeS004G006082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126159358865 : Int) * (-126159358865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F02AtanDown ^ 2) = (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) := pow_two q11EdgeS004G006082F02AtanDown
  have hBridge8 : (q11EdgeS004G006082F02AtanDown ^ 2) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F02AtanDown ^ 2)) = N3.frac (-15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F02AtanH0 = N3.frac (1781707371418653735228911127080096632829198454384965496208798520827961547490676967435701390925862758587369275425986526570593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73753914536d40a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F02AtanH1 = N3.frac (489551652530261251056736235086997726878138894425804779348286576754453708523548865149214893480667071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed6d70c798efa04e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15916183829227854088225 : Int) * (489551652530261251056736235086997726878138894425804779348286576754453708523548865149214893480667071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-7791794095573917402640859117990596081287660045686398182848413254707254566993980442642838897272758597711622751127486338975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH1) = N3.frac (-7791794095573917402640859117990596081287660045686398182848413254707254566993980442642838897272758597711622751127486338975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-7791794095573917402640859117990596081287660045686398182848413254707254566993980442642838897272758597711622751127486338975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1781707371418653735228911127080096632829198454384965496208798520827961547490676967435701390925862758587369275425986526570593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH1)) = N3.frac (1781707371418653735228911127080096632829198454384965496208798520827961547490676967435701390925862758587369275425986526570593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1781707371418653735228911127080096632829198454384965496208798520827961547490676967435701390925862758587369275425986526570593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1781707371418653735228911127080096632829198454384965496208798520827961547490676967435701390925862758587369275425986526570593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082F02AtanDown ^ 2)) * q11EdgeS004G006082F02AtanH1)) = q11EdgeS004G006082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F02AtanDown ^ 2) 0 5 q11EdgeS004G006082F02AtanH1 q11EdgeS004G006082F02AtanH0 q11EdgeS004G006082F02AtanH1_exact hBridge33
theorem q11EdgeS004G006082F02AtanP0_exact : (q11EdgeS004G006082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G006082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31f59ca5dded44d4 : q11EdgeS004G006082F02AtanP1 = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanP1_exact : (q11EdgeS004G006082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G006082F02AtanP1 = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31f59ca5dded44d4
  have hBridge2 : q11EdgeS004G006082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126159358865 : Int) * (-126159358865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F02AtanDown ^ 2) = (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) := pow_two q11EdgeS004G006082F02AtanDown
  have hBridge10 : (q11EdgeS004G006082F02AtanDown ^ 2) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15916183829227854088225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F02AtanP0 * (q11EdgeS004G006082F02AtanDown ^ 2)) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15916183829227854088225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15916183829227854088225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F02AtanP0 * (q11EdgeS004G006082F02AtanDown ^ 2)) = q11EdgeS004G006082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F02AtanDown ^ 2) 0 q11EdgeS004G006082F02AtanP0 q11EdgeS004G006082F02AtanP1 q11EdgeS004G006082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e314635db37c303b : q11EdgeS004G006082F02AtanP2 = N3.frac (253324907685774236349808486112570846083650625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanP2_exact : (q11EdgeS004G006082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G006082F02AtanP2 = N3.frac (253324907685774236349808486112570846083650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e314635db37c303b
  have hBridge2 : q11EdgeS004G006082F02AtanP1 = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31f59ca5dded44d4
  have hBridge3 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126159358865 : Int) * (-126159358865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F02AtanDown ^ 2) = (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) := pow_two q11EdgeS004G006082F02AtanDown
  have hBridge10 : (q11EdgeS004G006082F02AtanDown ^ 2) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15916183829227854088225 : Int) * (15916183829227854088225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (253324907685774236349808486112570846083650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F02AtanP1 * (q11EdgeS004G006082F02AtanDown ^ 2)) = N3.frac (253324907685774236349808486112570846083650625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (253324907685774236349808486112570846083650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (253324907685774236349808486112570846083650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F02AtanP1 * (q11EdgeS004G006082F02AtanDown ^ 2)) = q11EdgeS004G006082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F02AtanDown ^ 2) 1 q11EdgeS004G006082F02AtanP1 q11EdgeS004G006082F02AtanP2 q11EdgeS004G006082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bccdaa8b9f0e3547 : q11EdgeS004G006082F02AtanP3 = N3.frac (4031965799248958829801070197338552438809995463755850150238826390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanP3_exact : (q11EdgeS004G006082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G006082F02AtanP3 = N3.frac (4031965799248958829801070197338552438809995463755850150238826390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bccdaa8b9f0e3547
  have hBridge2 : q11EdgeS004G006082F02AtanP2 = N3.frac (253324907685774236349808486112570846083650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e314635db37c303b
  have hBridge3 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126159358865 : Int) * (-126159358865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F02AtanDown ^ 2) = (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) := pow_two q11EdgeS004G006082F02AtanDown
  have hBridge10 : (q11EdgeS004G006082F02AtanDown ^ 2) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (253324907685774236349808486112570846083650625 : Int) * (15916183829227854088225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4031965799248958829801070197338552438809995463755850150238826390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F02AtanP2 * (q11EdgeS004G006082F02AtanDown ^ 2)) = N3.frac (4031965799248958829801070197338552438809995463755850150238826390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4031965799248958829801070197338552438809995463755850150238826390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4031965799248958829801070197338552438809995463755850150238826390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F02AtanP2 * (q11EdgeS004G006082F02AtanDown ^ 2)) = q11EdgeS004G006082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F02AtanDown ^ 2) 2 q11EdgeS004G006082F02AtanP2 q11EdgeS004G006082F02AtanP3 q11EdgeS004G006082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_df8bc4e0f70f6241 : q11EdgeS004G006082F02AtanP4 = N3.frac (64173508854006038762908811665718592972799958491380619385788904356396459256354927062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanP4_exact : (q11EdgeS004G006082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G006082F02AtanP4 = N3.frac (64173508854006038762908811665718592972799958491380619385788904356396459256354927062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df8bc4e0f70f6241
  have hBridge2 : q11EdgeS004G006082F02AtanP3 = N3.frac (4031965799248958829801070197338552438809995463755850150238826390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bccdaa8b9f0e3547
  have hBridge3 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126159358865 : Int) * (-126159358865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F02AtanDown ^ 2) = (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) := pow_two q11EdgeS004G006082F02AtanDown
  have hBridge10 : (q11EdgeS004G006082F02AtanDown ^ 2) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4031965799248958829801070197338552438809995463755850150238826390625 : Int) * (15916183829227854088225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (64173508854006038762908811665718592972799958491380619385788904356396459256354927062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F02AtanP3 * (q11EdgeS004G006082F02AtanDown ^ 2)) = N3.frac (64173508854006038762908811665718592972799958491380619385788904356396459256354927062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64173508854006038762908811665718592972799958491380619385788904356396459256354927062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (64173508854006038762908811665718592972799958491380619385788904356396459256354927062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F02AtanP3 * (q11EdgeS004G006082F02AtanDown ^ 2)) = q11EdgeS004G006082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F02AtanDown ^ 2) 3 q11EdgeS004G006082F02AtanP3 q11EdgeS004G006082F02AtanP4 q11EdgeS004G006082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8e1dde7712e55185 : q11EdgeS004G006082F02AtanP5 = N3.frac (1021397363886941432374684903836483417369222289683630676919468649476489667853302101273329345063604445592275390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanP5_exact : (q11EdgeS004G006082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G006082F02AtanP5 = N3.frac (1021397363886941432374684903836483417369222289683630676919468649476489667853302101273329345063604445592275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e1dde7712e55185
  have hBridge2 : q11EdgeS004G006082F02AtanP4 = N3.frac (64173508854006038762908811665718592972799958491380619385788904356396459256354927062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df8bc4e0f70f6241
  have hBridge3 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126159358865 : Int) * (-126159358865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F02AtanDown ^ 2) = (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) := pow_two q11EdgeS004G006082F02AtanDown
  have hBridge10 : (q11EdgeS004G006082F02AtanDown ^ 2) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64173508854006038762908811665718592972799958491380619385788904356396459256354927062890625 : Int) * (15916183829227854088225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1021397363886941432374684903836483417369222289683630676919468649476489667853302101273329345063604445592275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F02AtanP4 * (q11EdgeS004G006082F02AtanDown ^ 2)) = N3.frac (1021397363886941432374684903836483417369222289683630676919468649476489667853302101273329345063604445592275390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1021397363886941432374684903836483417369222289683630676919468649476489667853302101273329345063604445592275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1021397363886941432374684903836483417369222289683630676919468649476489667853302101273329345063604445592275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F02AtanP4 * (q11EdgeS004G006082F02AtanDown ^ 2)) = q11EdgeS004G006082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F02AtanDown ^ 2) 4 q11EdgeS004G006082F02AtanP4 q11EdgeS004G006082F02AtanP5 q11EdgeS004G006082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b750b08d37f2e278 : q11EdgeS004G006082F02AtanP6 = N3.frac (16256748206313295375295934517470366753094007262923952378987180945667299248050245725380632074233613122817887895162767732358965087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanP6_exact : (q11EdgeS004G006082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G006082F02AtanP6 = N3.frac (16256748206313295375295934517470366753094007262923952378987180945667299248050245725380632074233613122817887895162767732358965087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b750b08d37f2e278
  have hBridge2 : q11EdgeS004G006082F02AtanP5 = N3.frac (1021397363886941432374684903836483417369222289683630676919468649476489667853302101273329345063604445592275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e1dde7712e55185
  have hBridge3 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126159358865 : Int) * (-126159358865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15916183829227854088225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F02AtanDown ^ 2) = (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanDown) := pow_two q11EdgeS004G006082F02AtanDown
  have hBridge10 : (q11EdgeS004G006082F02AtanDown ^ 2) = N3.frac (15916183829227854088225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1021397363886941432374684903836483417369222289683630676919468649476489667853302101273329345063604445592275390625 : Int) * (15916183829227854088225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16256748206313295375295934517470366753094007262923952378987180945667299248050245725380632074233613122817887895162767732358965087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F02AtanP5 * (q11EdgeS004G006082F02AtanDown ^ 2)) = N3.frac (16256748206313295375295934517470366753094007262923952378987180945667299248050245725380632074233613122817887895162767732358965087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16256748206313295375295934517470366753094007262923952378987180945667299248050245725380632074233613122817887895162767732358965087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16256748206313295375295934517470366753094007262923952378987180945667299248050245725380632074233613122817887895162767732358965087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F02AtanP5 * (q11EdgeS004G006082F02AtanDown ^ 2)) = q11EdgeS004G006082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F02AtanDown ^ 2) 5 q11EdgeS004G006082F02AtanP5 q11EdgeS004G006082F02AtanP6 q11EdgeS004G006082F02AtanP5_exact hBridge19
def q11EdgeS004G006082F02AtanSeries : QI := ⟨((-3532635716163779606125531906053454964470045803545076766478370009318023645543932377508242403818197141421851225061221335728149213260930022000683594903807877353285 : Rat) / (9009 * 2 ^ 520)), ((-3532635716132813169305454753452374586370345161025455087939150587126038147949490848123611195122133961562156983836161737744412510746125353895749732060895130251451 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G006082F02AtanShifted : QI := ⟨((1927715470550102015408699591696570976746354573680887720351357013327452499385086958024695354479686621720168308607308591680385338170803436502143222673078403539014314814008753399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1927715470564867963171151771949216965698024546490939614555305875789961910256438319627685393940485201524238963012796912064185446596006053744474868082091290705009664421893473033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G006082F02AtanPositive : QI := ⟨((21233657507895628966801816855916181491231408267440986943332476450882655243928263332980920553759402149962437862985056182346043768863726041662628903896523653438475255310252539127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21233657507910394914637993976135168335450450305197838439442224633827169581520752124421855766649725012428866968044954679109274722632191630604265644966091244369514196680768979721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G006082F02AtanValue : QI := ⟨((395840494085 : Rat) / 274877906944), ((1583361976343 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_261f4660318127bd : q11EdgeS004G006082F02AtanSeries.lo = N3.frac (-3532635716163779606125531906053454964470045803545076766478370009318023645543932377508242403818197141421851225061221335728149213260930022000683594903807877353285) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5e7ecfe9f133abf : q11EdgeS004G006082F02AtanSeries.hi = N3.frac (-3532635716132813169305454753452374586370345161025455087939150587126038147949490848123611195122133961562156983836161737744412510746125353895749732060895130251451) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanSeries_exact : atser q11EdgeS004G006082F02AtanRatio = q11EdgeS004G006082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082F02AtanRatio q11EdgeS004G006082F02AtanDown q11EdgeS004G006082F02AtanUp q11EdgeS004G006082F02AtanH0 q11EdgeS004G006082F02AtanP6 q11EdgeS004G006082F02AtanSeries
    q11EdgeS004G006082F02AtanDown_exact q11EdgeS004G006082F02AtanUp_exact q11EdgeS004G006082F02AtanH0_exact q11EdgeS004G006082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F02AtanDown = N3.frac (-126159358865) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082F02AtanUp = N3.frac (-7884959929) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G006082F02AtanH0 = N3.frac (1781707371418653735228911127080096632829198454384965496208798520827961547490676967435701390925862758587369275425986526570593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73753914536d40a6
  have hBridge7 : q11EdgeS004G006082F02AtanP6 = N3.frac (16256748206313295375295934517470366753094007262923952378987180945667299248050245725380632074233613122817887895162767732358965087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b750b08d37f2e278
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-126159358865 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126159358864 rfl
  have hBridge11 : q11EdgeS004G006082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-126159358865 : Int) * (1781707371418653735228911127080096632829198454384965496208798520827961547490676967435701390925862758587369275425986526570593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-224779059663221780737916891804489530699976988057056194896848609559615977796297055776510570590795574370362780874742059952274300042856945 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanH0) = N3.frac (-224779059663221780737916891804489530699976988057056194896848609559615977796297055776510570590795574370362780874742059952274300042856945) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G006082F02AtanDown) = N3.frac (126159358865) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-126159358865) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (126159358865 : Int) * (16256748206313295375295934517470366753094007262923952378987180945667299248050245725380632074233613122817887895162767732358965087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2050940930938224089872704658365084611206751711364139317384814246159130872730115602019727400573767717807155239007179111933316949523199625244140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G006082F02AtanDown) * q11EdgeS004G006082F02AtanP6) = N3.frac (2050940930938224089872704658365084611206751711364139317384814246159130872730115602019727400573767717807155239007179111933316949523199625244140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2050940930938224089872704658365084611206751711364139317384814246159130872730115602019727400573767717807155239007179111933316949523199625244140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2050940930938224089872704658365084611206751711364139317384814246159130872730115602019727400573767717807155239007179111933316949523199625244140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G006082F02AtanDown) * q11EdgeS004G006082F02AtanP6) / (13 : Rat)) = N3.frac (2050940930938224089872704658365084611206751711364139317384814246159130872730115602019727400573767717807155239007179111933316949523199625244140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-224779059663221780737916891804489530699976988057056194896848609559615977796297055776510570590795574370362780874742059952274300042856945 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2050940930938224089872704658365084611206751711364139317384814246159130872730115602019727400573767717807155239007179111933316949523199625244140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3532635716163779606125531906053454964470045803545076766478370009318023645543932377508242403818197141421851225061221335728149213260930022000683594903807877353285 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanH0) - (((-q11EdgeS004G006082F02AtanDown) * q11EdgeS004G006082F02AtanP6) / (13 : Rat))) = N3.frac (-3532635716163779606125531906053454964470045803545076766478370009318023645543932377508242403818197141421851225061221335728149213260930022000683594903807877353285) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-224779059663221780737916891804489530699976988057056194896848609559615977796297055776510570590795574370362780874742059952274300042856945 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2050940930938224089872704658365084611206751711364139317384814246159130872730115602019727400573767717807155239007179111933316949523199625244140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3532635716160937001995251527464891395813551796273944208606419312224128292998755822118638463593797799244655983004340618566885263011790444708644440223219498447035 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanH0) + (((-q11EdgeS004G006082F02AtanDown) * q11EdgeS004G006082F02AtanP6) / (13 : Rat))) = N3.frac (-3532635716160937001995251527464891395813551796273944208606419312224128292998755822118638463593797799244655983004340618566885263011790444708644440223219498447035) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7884959929 : Int) * 1099511627776 - (-126159358865 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G006082F02AtanUp - q11EdgeS004G006082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3532635716160937001995251527464891395813551796273944208606419312224128292998755822118638463593797799244655983004340618566885263011790444708644440223219498447035 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3532635716132813169305454753452374586370345161025455087939150587126038147949490848123611195122133961562156983836161737744412510746125353895749732060895130251451 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanH0) + (((-q11EdgeS004G006082F02AtanDown) * q11EdgeS004G006082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G006082F02AtanUp - q11EdgeS004G006082F02AtanDown)) = N3.frac (-3532635716132813169305454753452374586370345161025455087939150587126038147949490848123611195122133961562156983836161737744412510746125353895749732060895130251451) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G006082F02AtanSeries.lo = N3.frac (-3532635716163779606125531906053454964470045803545076766478370009318023645543932377508242403818197141421851225061221335728149213260930022000683594903807877353285) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_261f4660318127bd
  have hBridge53 : q11EdgeS004G006082F02AtanSeries.hi = N3.frac (-3532635716132813169305454753452374586370345161025455087939150587126038147949490848123611195122133961562156983836161737744412510746125353895749732060895130251451) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5e7ecfe9f133abf
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3532635716163779606125531906053454964470045803545076766478370009318023645543932377508242403818197141421851225061221335728149213260930022000683594903807877353285 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3532635716163779606125531906053454964470045803545076766478370009318023645543932377508242403818197141421851225061221335728149213260930022000683594903807877353285 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanH0) - (((-q11EdgeS004G006082F02AtanDown) * q11EdgeS004G006082F02AtanP6) / (13 : Rat))) = q11EdgeS004G006082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3532635716132813169305454753452374586370345161025455087939150587126038147949490848123611195122133961562156983836161737744412510746125353895749732060895130251451 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3532635716132813169305454753452374586370345161025455087939150587126038147949490848123611195122133961562156983836161737744412510746125353895749732060895130251451 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G006082F02AtanDown * q11EdgeS004G006082F02AtanH0) + (((-q11EdgeS004G006082F02AtanDown) * q11EdgeS004G006082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G006082F02AtanUp - q11EdgeS004G006082F02AtanDown)) = q11EdgeS004G006082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2b8a6a7b112a71e4 : q11EdgeS004G006082F02AtanShifted.lo = N3.frac (1927715470550102015408699591696570976746354573680887720351357013327452499385086958024695354479686621720168308607308591680385338170803436502143222673078403539014314814008753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09c337771cb61455 : q11EdgeS004G006082F02AtanShifted.hi = N3.frac (1927715470564867963171151771949216965698024546490939614555305875789961910256438319627685393940485201524238963012796912064185446596006053744474868082091290705009664421893473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanShifted_exact : atanS q11EdgeS004G006082F02AtanReduced = q11EdgeS004G006082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082F02AtanReduced q11EdgeS004G006082F02AtanRatio q11EdgeS004G006082F02AtanIndex q11EdgeS004G006082F02AtanSeries q11EdgeS004G006082F02AtanShifted
    q11EdgeS004G006082F02AtanIndex_exact q11EdgeS004G006082F02AtanRatio_exact q11EdgeS004G006082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082F02AtanSeries.lo = N3.frac (-3532635716163779606125531906053454964470045803545076766478370009318023645543932377508242403818197141421851225061221335728149213260930022000683594903807877353285) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_261f4660318127bd
  have hBridge9 : q11EdgeS004G006082F02AtanSeries.hi = N3.frac (-3532635716132813169305454753452374586370345161025455087939150587126038147949490848123611195122133961562156983836161737744412510746125353895749732060895130251451) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5e7ecfe9f133abf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3532635716163779606125531906053454964470045803545076766478370009318023645543932377508242403818197141421851225061221335728149213260930022000683594903807877353285 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1927715470550102015408699591696570976746354573680887720351357013327452499385086958024695354479686621720168308607308591680385338170803436502143222673078403539014314814008753399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G006082F02AtanSeries.lo) = N3.frac (1927715470550102015408699591696570976746354573680887720351357013327452499385086958024695354479686621720168308607308591680385338170803436502143222673078403539014314814008753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3532635716132813169305454753452374586370345161025455087939150587126038147949490848123611195122133961562156983836161737744412510746125353895749732060895130251451 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1927715470564867963171151771949216965698024546490939614555305875789961910256438319627685393940485201524238963012796912064185446596006053744474868082091290705009664421893473033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G006082F02AtanSeries.hi) = N3.frac (1927715470564867963171151771949216965698024546490939614555305875789961910256438319627685393940485201524238963012796912064185446596006053744474868082091290705009664421893473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082F02AtanShifted.lo = N3.frac (1927715470550102015408699591696570976746354573680887720351357013327452499385086958024695354479686621720168308607308591680385338170803436502143222673078403539014314814008753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b8a6a7b112a71e4
  have hBridge21 : q11EdgeS004G006082F02AtanShifted.hi = N3.frac (1927715470564867963171151771949216965698024546490939614555305875789961910256438319627685393940485201524238963012796912064185446596006053744474868082091290705009664421893473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09c337771cb61455
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1927715470550102015408699591696570976746354573680887720351357013327452499385086958024695354479686621720168308607308591680385338170803436502143222673078403539014314814008753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1927715470550102015408699591696570976746354573680887720351357013327452499385086958024695354479686621720168308607308591680385338170803436502143222673078403539014314814008753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G006082F02AtanSeries.lo) = q11EdgeS004G006082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1927715470564867963171151771949216965698024546490939614555305875789961910256438319627685393940485201524238963012796912064185446596006053744474868082091290705009664421893473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1927715470564867963171151771949216965698024546490939614555305875789961910256438319627685393940485201524238963012796912064185446596006053744474868082091290705009664421893473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G006082F02AtanSeries.hi) = q11EdgeS004G006082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1e642c3849273b60 : q11EdgeS004G006082F02AtanPositive.lo = N3.frac (21233657507895628966801816855916181491231408267440986943332476450882655243928263332980920553759402149962437862985056182346043768863726041662628903896523653438475255310252539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27afab4386fb2210 : q11EdgeS004G006082F02AtanPositive.hi = N3.frac (21233657507910394914637993976135168335450450305197838439442224633827169581520752124421855766649725012428866968044954679109274722632191630604265644966091244369514196680768979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F02AtanPositive_exact : atanP q11EdgeS004G006082F02AtanMagnitude = q11EdgeS004G006082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082F02AtanMagnitude q11EdgeS004G006082F02AtanReduced q11EdgeS004G006082F02AtanShifted q11EdgeS004G006082F02AtanPositive
    q11EdgeS004G006082F02AtanReduced_exact q11EdgeS004G006082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F02AtanMagnitude = N3.frac (6385717213786091556661) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (1 : Int) * 839638707675000000000 < (6385717213786091556661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5546078506111091556660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082F02AtanShifted.lo = N3.frac (1927715470550102015408699591696570976746354573680887720351357013327452499385086958024695354479686621720168308607308591680385338170803436502143222673078403539014314814008753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b8a6a7b112a71e4
  have hBridge24 : q11EdgeS004G006082F02AtanShifted.hi = N3.frac (1927715470564867963171151771949216965698024546490939614555305875789961910256438319627685393940485201524238963012796912064185446596006053744474868082091290705009664421893473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09c337771cb61455
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1927715470564867963171151771949216965698024546490939614555305875789961910256438319627685393940485201524238963012796912064185446596006053744474868082091290705009664421893473033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21233657507895628966801816855916181491231408267440986943332476450882655243928263332980920553759402149962437862985056182346043768863726041662628903896523653438475255310252539127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082F02AtanShifted.hi) = N3.frac (21233657507895628966801816855916181491231408267440986943332476450882655243928263332980920553759402149962437862985056182346043768863726041662628903896523653438475255310252539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1927715470550102015408699591696570976746354573680887720351357013327452499385086958024695354479686621720168308607308591680385338170803436502143222673078403539014314814008753399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21233657507910394914637993976135168335450450305197838439442224633827169581520752124421855766649725012428866968044954679109274722632191630604265644966091244369514196680768979721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082F02AtanShifted.lo) = N3.frac (21233657507910394914637993976135168335450450305197838439442224633827169581520752124421855766649725012428866968044954679109274722632191630604265644966091244369514196680768979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082F02AtanPositive.lo = N3.frac (21233657507895628966801816855916181491231408267440986943332476450882655243928263332980920553759402149962437862985056182346043768863726041662628903896523653438475255310252539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e642c3849273b60
  have hBridge46 : q11EdgeS004G006082F02AtanPositive.hi = N3.frac (21233657507910394914637993976135168335450450305197838439442224633827169581520752124421855766649725012428866968044954679109274722632191630604265644966091244369514196680768979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27afab4386fb2210
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21233657507895628966801816855916181491231408267440986943332476450882655243928263332980920553759402149962437862985056182346043768863726041662628903896523653438475255310252539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21233657507895628966801816855916181491231408267440986943332476450882655243928263332980920553759402149962437862985056182346043768863726041662628903896523653438475255310252539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082F02AtanShifted.hi) = q11EdgeS004G006082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21233657507910394914637993976135168335450450305197838439442224633827169581520752124421855766649725012428866968044954679109274722632191630604265644966091244369514196680768979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21233657507910394914637993976135168335450450305197838439442224633827169581520752124421855766649725012428866968044954679109274722632191630604265644966091244369514196680768979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082F02AtanShifted.lo) = q11EdgeS004G006082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082F02AtanValue_exact : atanI q11EdgeS004G006082F02AtanArgument = q11EdgeS004G006082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082F02AtanArgument q11EdgeS004G006082F02AtanMagnitude q11EdgeS004G006082F02AtanPositive q11EdgeS004G006082F02AtanValue
    q11EdgeS004G006082F02AtanMagnitude_exact q11EdgeS004G006082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F02AtanArgument = N3.frac (6385717213786091556661) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (0 : Int) * 839638707675000000000 ≤ (6385717213786091556661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6385717213786091556661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082F02AtanPositive.lo = N3.frac (21233657507895628966801816855916181491231408267440986943332476450882655243928263332980920553759402149962437862985056182346043768863726041662628903896523653438475255310252539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e642c3849273b60
  have hBridge10 : q11EdgeS004G006082F02AtanPositive.hi = N3.frac (21233657507910394914637993976135168335450450305197838439442224633827169581520752124421855766649725012428866968044954679109274722632191630604265644966091244369514196680768979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27afab4386fb2210
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1583361976340 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21233657507895628966801816855916181491231408267440986943332476450882655243928263332980920553759402149962437862985056182346043768863726041662628903896523653438475255310252539127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13744642757176341588344240943760257667591060324046460283784434029462377360092393681482932341072310574805066583469964871366619168466207644152219499624010153672957197164899991552 rfl
  have hInt13 : (21233657507895628966801816855916181491231408267440986943332476450882655243928263332980920553759402149962437862985056182346043768863726041662628903896523653438475255310252539127 : Int) * 1099511627776 < ((1583361976340 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1000345236091829465130172045599662713568803772354525060443051938126657325812462850988757789809724701081102485182629468494399963644733108856498852902334038327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G006082F02AtanPositive.lo) = N3.frac (1583361976340) 1099511627776 := root129_rdn_cert (1583361976340 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1583361976343 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21233657507910394914637993976135168335450450305197838439442224633827169581520752124421855766649725012428866968044954679109274722632191630604265644966091244369514196680768979721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 489998111650609914421681633848663334679172315574645766110662110372048016540333101335540347959479481544642603640309434639182019305844373222875955612843558813317128443444330495 rfl
  have hInt17 : (21233657507910394914637993976135168335450450305197838439442224633827169581520752124421855766649725012428866968044954679109274722632191630604265644966091244369514196680768979721 : Int) * 1099511627776 ≤ (1583361976343 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14254989881617561139052731355511257046480691780826339578116823857216986669364523431136149782922555794341526465012284905221837112805096379785842396913500633186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G006082F02AtanPositive.hi) = N3.frac (1583361976343) 1099511627776 := root129_rup_cert (1583361976343 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082F02AtanValue.lo = N3.frac (395840494085) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G006082F02AtanValue.hi = N3.frac (1583361976343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1583361976340 : Int) * 274877906944 = (395840494085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082F02AtanPositive.lo) = q11EdgeS004G006082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1583361976343 : Int) * 1099511627776 = (1583361976343 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082F02AtanPositive.hi) = q11EdgeS004G006082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082F02 : EV := ⟨⟨((964960149133 : Rat) / 274877906944), ((120620018687 : Rat) / 34359738368)⟩, ⟨((1711888948037 : Rat) / 1099511627776), ((1711888948345 : Rat) / 1099511627776)⟩, ⟨((395840494085 : Rat) / 274877906944), ((1583361976343 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G006082F02AtU_exact : edge q11EdgeS004G006082F02U q11EdgeS004G006082Y = q11EdgeS004G006082F02 := by
  refine q11Edge082_exact q11EdgeS004G006082F02U q11EdgeS004G006082Y q11EdgeS004G006082F02LogArgument q11EdgeS004G006082F02AtanArgument q11EdgeS004G006082F02LogValue q11EdgeS004G006082F02AtanValue q11EdgeS004G006082F02
    q11EdgeS004G006082F02LogArgument_exact q11EdgeS004G006082F02AtanArgument_exact q11EdgeS004G006082F02LogValue_exact q11EdgeS004G006082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F02U = N3.frac (6385717213786091556661) (1357548392963695445000) := rfl
  have hBridge5 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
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
  have hInt17 : 0 < (1357548392963695445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1357548392963695444999 rfl
  have hInt18 : (0 : Int) * 1357548392963695445000 ≤ (6385717213786091556661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6385717213786091556661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082F02LogValue.lo = N3.frac (1711888948037) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G006082F02LogValue.hi = N3.frac (1711888948345) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1711888948037 : Int) * (1099511627776 : Int) = (1711888948037 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.lo) = N3.frac (1711888948037) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1711888948345 : Int) * (1099511627776 : Int) = (1711888948345 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.hi) = N3.frac (1711888948345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082F02AtanValue.lo = N3.frac (395840494085) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G006082F02AtanValue.hi = N3.frac (1583361976343) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1711888948037 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (612377320261 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.lo) - (1 : Rat)) = N3.frac (612377320261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6385717213786091556661 : Int) * (612377320261 : Int) * (1492640243332205683604266680320000 : Int) = (3910468395322865993540861224808521 : Int) * 1357548392963695445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.lo) - (1 : Rat))) = N3.frac (3910468395322865993540861224808521) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1166125190103285690315833344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (395840494085 : Int) * (1166125190103285690315833344 : Int) = (1038634377809259005007421875 : Int) * 271509678592739089 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082F02AtanValue.lo) = N3.frac (1038634377809259005007421875) (1166125190103285690315833344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1166125190103285690315833344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3910468395322865993540861224808521 : Int) * 1166125190103285690315833344 + (1038634377809259005007421875 : Int) * 1492640243332205683604266680320000) * (1492640243332205683604266680320000 : Int) = (5239920398918717519950361224808521 : Int) * 1492640243332205683604266680320000 * 1166125190103285690315833344 := rfl
  have hBridge57 : ((q11EdgeS004G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F02AtanValue.lo)) = N3.frac (5239920398918717519950361224808521) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1711888948345 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (612377320569 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.hi) - (1 : Rat)) = N3.frac (612377320569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6385717213786091556661 : Int) * (612377320569 : Int) * (1492640243332205683604266680320000 : Int) = (3910468397289666895386977424260109 : Int) * 1357548392963695445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.hi) - (1 : Rat))) = N3.frac (3910468397289666895386977424260109) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (1583361976343 : Int) * (4664500760413142761263333376 : Int) = (4154537511244907632914140625 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082F02AtanValue.hi) = N3.frac (4154537511244907632914140625) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3910468397289666895386977424260109 : Int) * 4664500760413142761263333376 + (4154537511244907632914140625 : Int) * 1492640243332205683604266680320000) * (1492640243332205683604266680320000 : Int) = (5239920400888037337919502424260109 : Int) * 1492640243332205683604266680320000 * 4664500760413142761263333376 := rfl
  have hBridge77 : ((q11EdgeS004G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F02AtanValue.hi)) = N3.frac (5239920400888037337919502424260109) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1492640243332205683604266680320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3859840596532 : Int) * 1492640243332205683604266680320000 ≤ (5239920398918717519950361224808521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 735949424537869821649853974839296 rfl
  have hInt80 : (5239920398918717519950361224808521 : Int) * 1099511627776 < ((3859840596532 : Int)+1) * 1492640243332205683604266680320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 756690818794335861954412705480703 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F02AtanValue.lo))) = N3.frac (3859840596532) 1099511627776 := root129_rdn_cert (3859840596532 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1492640243332205683604266680320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3859840597984 : Int)-1) * 1492640243332205683604266680320000 < (5239920400888037337919502424260109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204995016293877657659501218627583 rfl
  have hInt84 : (5239920400888037337919502424260109 : Int) * 1099511627776 ≤ (3859840597984 : Int) * 1492640243332205683604266680320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1287645227038328025944765461692416 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F02AtanValue.hi))) = N3.frac (3859840597984) 1099511627776 := root129_rup_cert (3859840597984 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082F02.g.lo = N3.frac (964960149133) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3859840596532 : Int) * 274877906944 = (964960149133 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F02AtanValue.lo))) = q11EdgeS004G006082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082F02.g.hi = N3.frac (120620018687) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3859840597984 : Int) * 34359738368 = (120620018687 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F02AtanValue.hi))) = q11EdgeS004G006082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082F02.l.lo = N3.frac (1711888948037) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1711888948037 : Int) * 1099511627776 = (1711888948037 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.lo) = q11EdgeS004G006082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082F02.l.hi = N3.frac (1711888948345) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1711888948345 : Int) * 1099511627776 = (1711888948345 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F02LogValue.hi) = q11EdgeS004G006082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082F02.a.lo = N3.frac (395840494085) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (395840494085 : Int) * 274877906944 = (395840494085 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G006082F02AtanValue.lo = q11EdgeS004G006082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082F02.a.hi = N3.frac (1583361976343) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1583361976343 : Int) * 1099511627776 = (1583361976343 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G006082F02AtanValue.hi = q11EdgeS004G006082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082F02_exact : edge (q11EdgeS004G006082X + frequencyEdge 2) q11EdgeS004G006082Y = q11EdgeS004G006082F02 := by
  rw [q11EdgeS004G006082F02U_exact]
  exact q11EdgeS004G006082F02AtU_exact

end Li2Lean.P0.Q11Data
end
