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
def q11EdgeS004G006082F01U : Rat := ((5028168820822396111661 : Rat) / 1357548392963695445000)
def q11EdgeS004G006082F01LogArgument : Rat := ((25987474850116629477268117584515131980178921 : Rat) / 1842937639238312068403657790713748025000000)
def q11EdgeS004G006082F01AtanArgument : Rat := ((5028168820822396111661 : Rat) / 839638707675000000000)
theorem q11EdgeS004G006082F01U_exact : q11EdgeS004G006082X + frequencyEdge 1 = q11EdgeS004G006082F01U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 2 + (3 : Int) * 1357548392963695445000) * (1357548392963695445000 : Int) = (5028168820822396111661 : Int) * 1357548392963695445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G006082X + frequencyEdge 1) = N3.frac (5028168820822396111661) (1357548392963695445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082F01U = N3.frac (5028168820822396111661) (1357548392963695445000) := rfl
  have hInt9 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5028168820822396111661 : Int) * 1357548392963695445000 = (5028168820822396111661 : Int) * 1357548392963695445000 := rfl
  have hBridge12 : (q11EdgeS004G006082X + frequencyEdge 1) = q11EdgeS004G006082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082F01LogArgument_exact : q11EdgeS004G006082F01U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082F01LogArgument := by
  have hBridge1 : q11EdgeS004G006082F01U = N3.frac (5028168820822396111661) (1357548392963695445000) := rfl
  have hInt2 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5028168820822396111661 : Int) * (5028168820822396111661 : Int) * (1842937639238312068403657790713748025000000 : Int) = (25282481690690485373362492584515131980178921 : Int) * 1357548392963695445000 * 1357548392963695445000 := rfl
  have hBridge6 : (q11EdgeS004G006082F01U * q11EdgeS004G006082F01U) = N3.frac (25282481690690485373362492584515131980178921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01U ^ 2) = (q11EdgeS004G006082F01U * q11EdgeS004G006082F01U) := pow_two q11EdgeS004G006082F01U
  have hBridge8 : (q11EdgeS004G006082F01U ^ 2) = N3.frac (25282481690690485373362492584515131980178921) (1842937639238312068403657790713748025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((25282481690690485373362492584515131980178921 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 1842937639238312068403657790713748025000000) * (1842937639238312068403657790713748025000000 : Int) = (25987474850116629477268117584515131980178921 : Int) * 1842937639238312068403657790713748025000000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082F01U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (25987474850116629477268117584515131980178921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082F01LogArgument = N3.frac (25987474850116629477268117584515131980178921) (1842937639238312068403657790713748025000000) := rfl
  have hInt23 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25987474850116629477268117584515131980178921 : Int) * 1842937639238312068403657790713748025000000 = (25987474850116629477268117584515131980178921 : Int) * 1842937639238312068403657790713748025000000 := rfl
  have hBridge26 : ((q11EdgeS004G006082F01U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082F01AtanArgument_exact : q11EdgeS004G006082F01U / q11EdgeS004G006082Y = q11EdgeS004G006082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G006082F01U = N3.frac (5028168820822396111661) (1357548392963695445000) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5028168820822396111661 : Int) * 271509678592739089 * (839638707675000000000 : Int) = (5028168820822396111661 : Int) * 1357548392963695445000 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082F01U / q11EdgeS004G006082Y) = N3.frac (5028168820822396111661) (839638707675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082F01AtanArgument = N3.frac (5028168820822396111661) (839638707675000000000) := rfl
  have hInt10 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5028168820822396111661 : Int) * 839638707675000000000 = (5028168820822396111661 : Int) * 839638707675000000000 := rfl
  have hBridge13 : (q11EdgeS004G006082F01U / q11EdgeS004G006082Y) = q11EdgeS004G006082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082F01LogK : Int := 4
def q11EdgeS004G006082F01LogDown : Rat := ((242255304163 : Rat) / 274877906944)
def q11EdgeS004G006082F01LogUp : Rat := ((969021216653 : Rat) / 1099511627776)
def q11EdgeS004G006082F01LogY : Rat := ((-32622602781 : Rat) / 517133211107)
theorem q11EdgeS004G006082F01LogK_exact : logRed q11EdgeS004G006082F01LogArgument = q11EdgeS004G006082F01LogK := by
  have hBridge1 : q11EdgeS004G006082F01LogArgument = N3.frac (25987474850116629477268117584515131980178921) (1842937639238312068403657790713748025000000) := rfl
  have hInt2 : (1842937639238312068403657790713748025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (556757453747392989567164715704821950659481 : Int) * 25987474850116629477268117584515131980178921 + (-7850900659262287455673510035751001520342893 : Int) * 1842937639238312068403657790713748025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082F01LogArgument.num = (25987474850116629477268117584515131980178921 : Int) ∧ q11EdgeS004G006082F01LogArgument.den = (1842937639238312068403657790713748025000000 : Nat) := N3.canonical hInt2 (556757453747392989567164715704821950659481) (-7850900659262287455673510035751001520342893) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25987474850116629477268117584515131980178921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25987474850116629477268117584515131980178921 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25987474850116629477268117584515131980178921 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (25987474850116629477268117584515131980178921 : Int) * 1 * (29487002227812993094458524651419968400000000 : Int) = (25987474850116629477268117584515131980178921 : Int) * 1842937639238312068403657790713748025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082F01LogArgument / pow2z (4 : Int)) = N3.frac (25987474850116629477268117584515131980178921) (29487002227812993094458524651419968400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (29487002227812993094458524651419968400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29487002227812993094458524651419968399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25987474850116629477268117584515131980178921 : Int) * 3 ≤ (4 : Int) * 29487002227812993094458524651419968400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39985584360902083946029745852134477659463237 rfl
  have hBridge42 : (q11EdgeS004G006082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (29487002227812993094458524651419968400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29487002227812993094458524651419968399999999 rfl
  have hInt45 : (2 : Int) * 29487002227812993094458524651419968400000000 ≤ (25987474850116629477268117584515131980178921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18988420094723902242887303450705459140536763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G006082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G006082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25987474850116629477268117584515131980178921 : Int) - (Nat.log2 1842937639238312068403657790713748025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G006082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G006082F01LogDown_exact : rdn (q11EdgeS004G006082F01LogArgument / pow2z q11EdgeS004G006082F01LogK) = q11EdgeS004G006082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G006082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G006082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F01LogArgument = N3.frac (25987474850116629477268117584515131980178921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29487002227812993094458524651419968400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25987474850116629477268117584515131980178921 : Int) * 1 * (29487002227812993094458524651419968400000000 : Int) = (25987474850116629477268117584515131980178921 : Int) * 1842937639238312068403657790713748025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F01LogArgument / pow2z q11EdgeS004G006082F01LogK) = N3.frac (25987474850116629477268117584515131980178921) (29487002227812993094458524651419968400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29487002227812993094458524651419968400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (969021216652 : Int) * 29487002227812993094458524651419968400000000 ≤ (25987474850116629477268117584515131980178921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24015858471858038065690036854605799633309696 rfl
  have hInt18 : (25987474850116629477268117584515131980178921 : Int) * 1099511627776 < ((969021216652 : Int)+1) * 29487002227812993094458524651419968400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5471143755954955028768487796814168766690303 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082F01LogArgument / pow2z q11EdgeS004G006082F01LogK)) = N3.frac (969021216652) 1099511627776 := root129_rdn_cert (969021216652 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082F01LogDown = N3.frac (242255304163) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (969021216652 : Int) * 274877906944 = (242255304163 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082F01LogArgument / pow2z q11EdgeS004G006082F01LogK)) = q11EdgeS004G006082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082F01LogUp_exact : rup (q11EdgeS004G006082F01LogArgument / pow2z q11EdgeS004G006082F01LogK) = q11EdgeS004G006082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G006082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G006082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F01LogArgument = N3.frac (25987474850116629477268117584515131980178921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29487002227812993094458524651419968400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25987474850116629477268117584515131980178921 : Int) * 1 * (29487002227812993094458524651419968400000000 : Int) = (25987474850116629477268117584515131980178921 : Int) * 1842937639238312068403657790713748025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F01LogArgument / pow2z q11EdgeS004G006082F01LogK) = N3.frac (25987474850116629477268117584515131980178921) (29487002227812993094458524651419968400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29487002227812993094458524651419968400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((969021216653 : Int)-1) * 29487002227812993094458524651419968400000000 < (25987474850116629477268117584515131980178921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24015858471858038065690036854605799633309695 rfl
  have hInt18 : (25987474850116629477268117584515131980178921 : Int) * 1099511627776 ≤ (969021216653 : Int) * 29487002227812993094458524651419968400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5471143755954955028768487796814168766690304 rfl
  have hBridge19 : (rup (q11EdgeS004G006082F01LogArgument / pow2z q11EdgeS004G006082F01LogK)) = N3.frac (969021216653) 1099511627776 := root129_rup_cert (969021216653 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082F01LogUp = N3.frac (969021216653) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (969021216653 : Int) * 1099511627776 = (969021216653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082F01LogArgument / pow2z q11EdgeS004G006082F01LogK)) = q11EdgeS004G006082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082F01LogY_exact : logCoordinate q11EdgeS004G006082F01LogDown = q11EdgeS004G006082F01LogY := by
  have hBridge1 : q11EdgeS004G006082F01LogDown = N3.frac (242255304163) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((242255304163 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-32622602781 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082F01LogDown - (1 : Rat)) = N3.frac (-32622602781) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((242255304163 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (517133211107 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082F01LogDown + (1 : Rat)) = N3.frac (517133211107) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-32622602781 : Int) * 274877906944 * (517133211107 : Int) = (-32622602781 : Int) * 274877906944 * (517133211107 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082F01LogDown - (1 : Rat)) / (q11EdgeS004G006082F01LogDown + (1 : Rat))) = N3.frac (-32622602781) (517133211107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082F01LogDown = ((q11EdgeS004G006082F01LogDown - (1 : Rat)) / (q11EdgeS004G006082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082F01LogDown = N3.frac (-32622602781) (517133211107) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt23 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-32622602781 : Int) * 517133211107 = (-32622602781 : Int) * 517133211107 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082F01LogDown = q11EdgeS004G006082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082F01LogH0 : Rat := ((527305279424470260456510043064065024161009592714607427420119779322137552618596719650281551632108603620074661806149721068 : Rat) / 526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865)
def q11EdgeS004G006082F01LogH1 : Rat := ((1973871403556872712841518865220028321067092372265517205921268406314558678480977643687949160194369 : Rat) / 5907468603493250216210507627040454073442290505148505348885231156948427136934317077154997105197155)
def q11EdgeS004G006082F01LogH2 : Rat := ((1476868637364460821840986413760381886066761772795566497747351083792465248 : Rat) / 7363347690677670804722137643496184655369356138308626911877130640175331865)
def q11EdgeS004G006082F01LogH3 : Rat := ((789130659541373582331452591128636332532290060775 : Rat) / 5506814460096873263507219022619094362725837613277)
def q11EdgeS004G006082F01LogH4 : Rat := ((2951272446238069490225588 : Rat) / 26475249044953865788379451)
def q11EdgeS004G006082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082F01LogP1 : Rat := ((1064234212206908933961 : Rat) / 267426758029837028165449)
def q11EdgeS004G006082F01LogP2 : Rat := ((1132594458431660076622301054416877459149521 : Rat) / 71517070910349003422171675618429796918517371601)
def q11EdgeS004G006082F01LogP3 : Rat := ((1205345771218928429500225098699558591046755037171449715813782681 : Rat) / 19125578417344599492784773099990090013946379580022407563317222442013849)
def q11EdgeS004G006082F01LogP4 : Rat := ((1282770207270105385230877488629794481071935277635931741056156539737228550116634529441 : Rat) / 5114691431595887633082690586182211318997654117011692942757775893461841676999408724809521303201)
def q11EdgeS004G006082F01LogP5 : Rat := ((1365167940976593891911327859422714384318523630170992360179526003626788158970247550900879948191680179245801 : Rat) / 1367805347874674188149704656039078348651599577137900310113627621144987458626512294038291007370439608259215216721302249)
def q11EdgeS004G006082F01LogP6 : Rat := ((1452858428195353354347465589774576125829403054686731659477745880393485110441329491452839582043545735772855237121014081895547761 : Rat) / 365787749797997555132545956065252819857039781848080611394792236194013702932813274795308010863493323866953170874416348414397203791198707794801)
theorem q11EdgeS004G006082F01LogH6_exact : hsum (q11EdgeS004G006082F01LogY ^ 2) 6 0 = q11EdgeS004G006082F01LogH6 := by
  have hBridge1 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt2 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge6 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge8 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082F01LogH5_exact : hsum (q11EdgeS004G006082F01LogY ^ 2) 5 1 = q11EdgeS004G006082F01LogH5 := by
  have hBridge1 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt2 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge6 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge8 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1064234212206908933961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 267426758029837028165449 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH6)) = q11EdgeS004G006082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F01LogY ^ 2) 5 0 q11EdgeS004G006082F01LogH6 q11EdgeS004G006082F01LogH5 q11EdgeS004G006082F01LogH6_exact hBridge32
theorem q11EdgeS004G006082F01LogH4_exact : hsum (q11EdgeS004G006082F01LogY ^ 2) 4 2 = q11EdgeS004G006082F01LogH4 := by
  have hBridge1 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt2 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge6 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge8 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F01LogH4 = N3.frac (2951272446238069490225588) (26475249044953865788379451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2941694338328207309819939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1064234212206908933961 : Int) * (1 : Int) * (2941694338328207309819939 : Int) = (1064234212206908933961 : Int) * 267426758029837028165449 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH5) = N3.frac (1064234212206908933961) (2941694338328207309819939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2941694338328207309819939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26475249044953865788379451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2941694338328207309819939 + (1064234212206908933961 : Int) * 9) * (26475249044953865788379451 : Int) = (2951272446238069490225588 : Int) * 9 * 2941694338328207309819939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH5)) = N3.frac (2951272446238069490225588) (26475249044953865788379451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26475249044953865788379451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26475249044953865788379451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2951272446238069490225588 : Int) * 26475249044953865788379451 = (2951272446238069490225588 : Int) * 26475249044953865788379451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH5)) = q11EdgeS004G006082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F01LogY ^ 2) 4 1 q11EdgeS004G006082F01LogH5 q11EdgeS004G006082F01LogH4 q11EdgeS004G006082F01LogH5_exact hBridge32
theorem q11EdgeS004G006082F01LogH3_exact : hsum (q11EdgeS004G006082F01LogY ^ 2) 3 3 = q11EdgeS004G006082F01LogH3 := by
  have hBridge1 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt2 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge6 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge8 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F01LogH3 = N3.frac (789130659541373582331452591128636332532290060775) (5506814460096873263507219022619094362725837613277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F01LogH4 = N3.frac (2951272446238069490225588) (26475249044953865788379451) := rfl
  have hInt19 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26475249044953865788379451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (786687780013839037643888431802727766103691087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1064234212206908933961 : Int) * (2951272446238069490225588 : Int) * (786687780013839037643888431802727766103691087611 : Int) = (348982789647792098223451332272652346942710452 : Int) * 267426758029837028165449 * 26475249044953865788379451 := rfl
  have hBridge23 : ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH4) = N3.frac (348982789647792098223451332272652346942710452) (786687780013839037643888431802727766103691087611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (786687780013839037643888431802727766103691087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5506814460096873263507219022619094362725837613277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 786687780013839037643888431802727766103691087611 + (348982789647792098223451332272652346942710452 : Int) * 7) * (5506814460096873263507219022619094362725837613277 : Int) = (789130659541373582331452591128636332532290060775 : Int) * 7 * 786687780013839037643888431802727766103691087611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH4)) = N3.frac (789130659541373582331452591128636332532290060775) (5506814460096873263507219022619094362725837613277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5506814460096873263507219022619094362725837613277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5506814460096873263507219022619094362725837613277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (789130659541373582331452591128636332532290060775 : Int) * 5506814460096873263507219022619094362725837613277 = (789130659541373582331452591128636332532290060775 : Int) * 5506814460096873263507219022619094362725837613277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH4)) = q11EdgeS004G006082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F01LogY ^ 2) 3 2 q11EdgeS004G006082F01LogH4 q11EdgeS004G006082F01LogH3 q11EdgeS004G006082F01LogH4_exact hBridge32
theorem q11EdgeS004G006082F01LogH2_exact : hsum (q11EdgeS004G006082F01LogY ^ 2) 2 4 = q11EdgeS004G006082F01LogH2 := by
  have hBridge1 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt2 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge6 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge8 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F01LogH2 = N3.frac (1476868637364460821840986413760381886066761772795566497747351083792465248) (7363347690677670804722137643496184655369356138308626911877130640175331865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F01LogH3 = N3.frac (789130659541373582331452591128636332532290060775) (5506814460096873263507219022619094362725837613277) := rfl
  have hInt19 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5506814460096873263507219022619094362725837613277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1472669538135534160944427528699236931073871227661725382375426128035066373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1064234212206908933961 : Int) * (789130659541373582331452591128636332532290060775 : Int) * (1472669538135534160944427528699236931073871227661725382375426128035066373 : Int) = (839819845785332179311777012228990998578109026768223074384991151479775 : Int) * 267426758029837028165449 * 5506814460096873263507219022619094362725837613277 := rfl
  have hBridge23 : ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH3) = N3.frac (839819845785332179311777012228990998578109026768223074384991151479775) (1472669538135534160944427528699236931073871227661725382375426128035066373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1472669538135534160944427528699236931073871227661725382375426128035066373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7363347690677670804722137643496184655369356138308626911877130640175331865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1472669538135534160944427528699236931073871227661725382375426128035066373 + (839819845785332179311777012228990998578109026768223074384991151479775 : Int) * 5) * (7363347690677670804722137643496184655369356138308626911877130640175331865 : Int) = (1476868637364460821840986413760381886066761772795566497747351083792465248 : Int) * 5 * 1472669538135534160944427528699236931073871227661725382375426128035066373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH3)) = N3.frac (1476868637364460821840986413760381886066761772795566497747351083792465248) (7363347690677670804722137643496184655369356138308626911877130640175331865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7363347690677670804722137643496184655369356138308626911877130640175331865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7363347690677670804722137643496184655369356138308626911877130640175331865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1476868637364460821840986413760381886066761772795566497747351083792465248 : Int) * 7363347690677670804722137643496184655369356138308626911877130640175331865 = (1476868637364460821840986413760381886066761772795566497747351083792465248 : Int) * 7363347690677670804722137643496184655369356138308626911877130640175331865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH3)) = q11EdgeS004G006082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F01LogY ^ 2) 2 3 q11EdgeS004G006082F01LogH3 q11EdgeS004G006082F01LogH2 q11EdgeS004G006082F01LogH3_exact hBridge32
theorem q11EdgeS004G006082F01LogH1_exact : hsum (q11EdgeS004G006082F01LogY ^ 2) 1 5 = q11EdgeS004G006082F01LogH1 := by
  have hBridge1 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt2 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge6 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge8 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F01LogH1 = N3.frac (1973871403556872712841518865220028321067092372265517205921268406314558678480977643687949160194369) (5907468603493250216210507627040454073442290505148505348885231156948427136934317077154997105197155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F01LogH2 = N3.frac (1476868637364460821840986413760381886066761772795566497747351083792465248) (7363347690677670804722137643496184655369356138308626911877130640175331865) := rfl
  have hInt19 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7363347690677670804722137643496184655369356138308626911877130640175331865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1969156201164416738736835875680151357814096835049501782961743718982809045644772359051665701732385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1064234212206908933961 : Int) * (1476868637364460821840986413760381886066761772795566497747351083792465248 : Int) * (1969156201164416738736835875680151357814096835049501782961743718982809045644772359051665701732385 : Int) = (1571734130818658034894329846625654417665179072005140986508229110583210945401761545427819487328 : Int) * 267426758029837028165449 * 7363347690677670804722137643496184655369356138308626911877130640175331865 := rfl
  have hBridge23 : ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH2) = N3.frac (1571734130818658034894329846625654417665179072005140986508229110583210945401761545427819487328) (1969156201164416738736835875680151357814096835049501782961743718982809045644772359051665701732385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1969156201164416738736835875680151357814096835049501782961743718982809045644772359051665701732385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5907468603493250216210507627040454073442290505148505348885231156948427136934317077154997105197155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1969156201164416738736835875680151357814096835049501782961743718982809045644772359051665701732385 + (1571734130818658034894329846625654417665179072005140986508229110583210945401761545427819487328 : Int) * 3) * (5907468603493250216210507627040454073442290505148505348885231156948427136934317077154997105197155 : Int) = (1973871403556872712841518865220028321067092372265517205921268406314558678480977643687949160194369 : Int) * 3 * 1969156201164416738736835875680151357814096835049501782961743718982809045644772359051665701732385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH2)) = N3.frac (1973871403556872712841518865220028321067092372265517205921268406314558678480977643687949160194369) (5907468603493250216210507627040454073442290505148505348885231156948427136934317077154997105197155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5907468603493250216210507627040454073442290505148505348885231156948427136934317077154997105197155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5907468603493250216210507627040454073442290505148505348885231156948427136934317077154997105197155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1973871403556872712841518865220028321067092372265517205921268406314558678480977643687949160194369 : Int) * 5907468603493250216210507627040454073442290505148505348885231156948427136934317077154997105197155 = (1973871403556872712841518865220028321067092372265517205921268406314558678480977643687949160194369 : Int) * 5907468603493250216210507627040454073442290505148505348885231156948427136934317077154997105197155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH2)) = q11EdgeS004G006082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F01LogY ^ 2) 1 4 q11EdgeS004G006082F01LogH2 q11EdgeS004G006082F01LogH1 q11EdgeS004G006082F01LogH2_exact hBridge32
theorem q11EdgeS004G006082F01LogH0_exact : hsum (q11EdgeS004G006082F01LogY ^ 2) 0 6 = q11EdgeS004G006082F01LogH0 := by
  have hBridge1 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt2 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge6 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge8 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F01LogH0 = N3.frac (527305279424470260456510043064065024161009592714607427420119779322137552618596719650281551632108603620074661806149721068) (526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F01LogH1 = N3.frac (1973871403556872712841518865220028321067092372265517205921268406314558678480977643687949160194369) (5907468603493250216210507627040454073442290505148505348885231156948427136934317077154997105197155) := rfl
  have hInt19 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5907468603493250216210507627040454073442290505148505348885231156948427136934317077154997105197155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1064234212206908933961 : Int) * (1973871403556872712841518865220028321067092372265517205921268406314558678480977643687949160194369 : Int) * (526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865 : Int) = (700220492720698018873750489019859930143755516515808026373145181317381047389486445539513794489354440276803368448355203 : Int) * 267426758029837028165449 * 5907468603493250216210507627040454073442290505148505348885231156948427136934317077154997105197155 := rfl
  have hBridge23 : ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH1) = N3.frac (700220492720698018873750489019859930143755516515808026373145181317381047389486445539513794489354440276803368448355203) (526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865 + (700220492720698018873750489019859930143755516515808026373145181317381047389486445539513794489354440276803368448355203 : Int) * 1) * (526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865 : Int) = (527305279424470260456510043064065024161009592714607427420119779322137552618596719650281551632108603620074661806149721068 : Int) * 1 * 526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH1)) = N3.frac (527305279424470260456510043064065024161009592714607427420119779322137552618596719650281551632108603620074661806149721068) (526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (527305279424470260456510043064065024161009592714607427420119779322137552618596719650281551632108603620074661806149721068 : Int) * 526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865 = (527305279424470260456510043064065024161009592714607427420119779322137552618596719650281551632108603620074661806149721068 : Int) * 526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082F01LogY ^ 2) * q11EdgeS004G006082F01LogH1)) = q11EdgeS004G006082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F01LogY ^ 2) 0 5 q11EdgeS004G006082F01LogH1 q11EdgeS004G006082F01LogH0 q11EdgeS004G006082F01LogH1_exact hBridge32
theorem q11EdgeS004G006082F01LogP0_exact : (q11EdgeS004G006082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082F01LogP0 := by
  have hBridge1 : q11EdgeS004G006082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082F01LogP1_exact : (q11EdgeS004G006082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082F01LogP1 := by
  have hBridge1 : q11EdgeS004G006082F01LogP1 = N3.frac (1064234212206908933961) (267426758029837028165449) := rfl
  have hBridge2 : q11EdgeS004G006082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt4 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge8 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge10 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1064234212206908933961 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 1 * 267426758029837028165449 := rfl
  have hBridge15 : (q11EdgeS004G006082F01LogP0 * (q11EdgeS004G006082F01LogY ^ 2)) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1064234212206908933961 : Int) * 267426758029837028165449 = (1064234212206908933961 : Int) * 267426758029837028165449 := rfl
  have hBridge19 : (q11EdgeS004G006082F01LogP0 * (q11EdgeS004G006082F01LogY ^ 2)) = q11EdgeS004G006082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F01LogY ^ 2) 0 q11EdgeS004G006082F01LogP0 q11EdgeS004G006082F01LogP1 q11EdgeS004G006082F01LogP0_exact hBridge19
theorem q11EdgeS004G006082F01LogP2_exact : (q11EdgeS004G006082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082F01LogP2 := by
  have hBridge1 : q11EdgeS004G006082F01LogP2 = N3.frac (1132594458431660076622301054416877459149521) (71517070910349003422171675618429796918517371601) := rfl
  have hBridge2 : q11EdgeS004G006082F01LogP1 = N3.frac (1064234212206908933961) (267426758029837028165449) := rfl
  have hBridge3 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt4 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge8 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge10 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge9.trans hBridge8
  have hInt11 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (71517070910349003422171675618429796918517371601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1064234212206908933961 : Int) * (1064234212206908933961 : Int) * (71517070910349003422171675618429796918517371601 : Int) = (1132594458431660076622301054416877459149521 : Int) * 267426758029837028165449 * 267426758029837028165449 := rfl
  have hBridge15 : (q11EdgeS004G006082F01LogP1 * (q11EdgeS004G006082F01LogY ^ 2)) = N3.frac (1132594458431660076622301054416877459149521) (71517070910349003422171675618429796918517371601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71517070910349003422171675618429796918517371601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (71517070910349003422171675618429796918517371601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1132594458431660076622301054416877459149521 : Int) * 71517070910349003422171675618429796918517371601 = (1132594458431660076622301054416877459149521 : Int) * 71517070910349003422171675618429796918517371601 := rfl
  have hBridge19 : (q11EdgeS004G006082F01LogP1 * (q11EdgeS004G006082F01LogY ^ 2)) = q11EdgeS004G006082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F01LogY ^ 2) 1 q11EdgeS004G006082F01LogP1 q11EdgeS004G006082F01LogP2 q11EdgeS004G006082F01LogP1_exact hBridge19
theorem q11EdgeS004G006082F01LogP3_exact : (q11EdgeS004G006082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082F01LogP3 := by
  have hBridge1 : q11EdgeS004G006082F01LogP3 = N3.frac (1205345771218928429500225098699558591046755037171449715813782681) (19125578417344599492784773099990090013946379580022407563317222442013849) := rfl
  have hBridge2 : q11EdgeS004G006082F01LogP2 = N3.frac (1132594458431660076622301054416877459149521) (71517070910349003422171675618429796918517371601) := rfl
  have hBridge3 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt4 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge8 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge10 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge9.trans hBridge8
  have hInt11 : (71517070910349003422171675618429796918517371601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19125578417344599492784773099990090013946379580022407563317222442013849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1132594458431660076622301054416877459149521 : Int) * (1064234212206908933961 : Int) * (19125578417344599492784773099990090013946379580022407563317222442013849 : Int) = (1205345771218928429500225098699558591046755037171449715813782681 : Int) * 71517070910349003422171675618429796918517371601 * 267426758029837028165449 := rfl
  have hBridge15 : (q11EdgeS004G006082F01LogP2 * (q11EdgeS004G006082F01LogY ^ 2)) = N3.frac (1205345771218928429500225098699558591046755037171449715813782681) (19125578417344599492784773099990090013946379580022407563317222442013849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19125578417344599492784773099990090013946379580022407563317222442013849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19125578417344599492784773099990090013946379580022407563317222442013849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1205345771218928429500225098699558591046755037171449715813782681 : Int) * 19125578417344599492784773099990090013946379580022407563317222442013849 = (1205345771218928429500225098699558591046755037171449715813782681 : Int) * 19125578417344599492784773099990090013946379580022407563317222442013849 := rfl
  have hBridge19 : (q11EdgeS004G006082F01LogP2 * (q11EdgeS004G006082F01LogY ^ 2)) = q11EdgeS004G006082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F01LogY ^ 2) 2 q11EdgeS004G006082F01LogP2 q11EdgeS004G006082F01LogP3 q11EdgeS004G006082F01LogP2_exact hBridge19
theorem q11EdgeS004G006082F01LogP4_exact : (q11EdgeS004G006082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082F01LogP4 := by
  have hBridge1 : q11EdgeS004G006082F01LogP4 = N3.frac (1282770207270105385230877488629794481071935277635931741056156539737228550116634529441) (5114691431595887633082690586182211318997654117011692942757775893461841676999408724809521303201) := rfl
  have hBridge2 : q11EdgeS004G006082F01LogP3 = N3.frac (1205345771218928429500225098699558591046755037171449715813782681) (19125578417344599492784773099990090013946379580022407563317222442013849) := rfl
  have hBridge3 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt4 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge8 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge10 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge9.trans hBridge8
  have hInt11 : (19125578417344599492784773099990090013946379580022407563317222442013849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5114691431595887633082690586182211318997654117011692942757775893461841676999408724809521303201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1205345771218928429500225098699558591046755037171449715813782681 : Int) * (1064234212206908933961 : Int) * (5114691431595887633082690586182211318997654117011692942757775893461841676999408724809521303201 : Int) = (1282770207270105385230877488629794481071935277635931741056156539737228550116634529441 : Int) * 19125578417344599492784773099990090013946379580022407563317222442013849 * 267426758029837028165449 := rfl
  have hBridge15 : (q11EdgeS004G006082F01LogP3 * (q11EdgeS004G006082F01LogY ^ 2)) = N3.frac (1282770207270105385230877488629794481071935277635931741056156539737228550116634529441) (5114691431595887633082690586182211318997654117011692942757775893461841676999408724809521303201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5114691431595887633082690586182211318997654117011692942757775893461841676999408724809521303201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5114691431595887633082690586182211318997654117011692942757775893461841676999408724809521303201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1282770207270105385230877488629794481071935277635931741056156539737228550116634529441 : Int) * 5114691431595887633082690586182211318997654117011692942757775893461841676999408724809521303201 = (1282770207270105385230877488629794481071935277635931741056156539737228550116634529441 : Int) * 5114691431595887633082690586182211318997654117011692942757775893461841676999408724809521303201 := rfl
  have hBridge19 : (q11EdgeS004G006082F01LogP3 * (q11EdgeS004G006082F01LogY ^ 2)) = q11EdgeS004G006082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F01LogY ^ 2) 3 q11EdgeS004G006082F01LogP3 q11EdgeS004G006082F01LogP4 q11EdgeS004G006082F01LogP3_exact hBridge19
theorem q11EdgeS004G006082F01LogP5_exact : (q11EdgeS004G006082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082F01LogP5 := by
  have hBridge1 : q11EdgeS004G006082F01LogP5 = N3.frac (1365167940976593891911327859422714384318523630170992360179526003626788158970247550900879948191680179245801) (1367805347874674188149704656039078348651599577137900310113627621144987458626512294038291007370439608259215216721302249) := rfl
  have hBridge2 : q11EdgeS004G006082F01LogP4 = N3.frac (1282770207270105385230877488629794481071935277635931741056156539737228550116634529441) (5114691431595887633082690586182211318997654117011692942757775893461841676999408724809521303201) := rfl
  have hBridge3 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt4 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge8 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge10 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge9.trans hBridge8
  have hInt11 : (5114691431595887633082690586182211318997654117011692942757775893461841676999408724809521303201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1367805347874674188149704656039078348651599577137900310113627621144987458626512294038291007370439608259215216721302249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1282770207270105385230877488629794481071935277635931741056156539737228550116634529441 : Int) * (1064234212206908933961 : Int) * (1367805347874674188149704656039078348651599577137900310113627621144987458626512294038291007370439608259215216721302249 : Int) = (1365167940976593891911327859422714384318523630170992360179526003626788158970247550900879948191680179245801 : Int) * 5114691431595887633082690586182211318997654117011692942757775893461841676999408724809521303201 * 267426758029837028165449 := rfl
  have hBridge15 : (q11EdgeS004G006082F01LogP4 * (q11EdgeS004G006082F01LogY ^ 2)) = N3.frac (1365167940976593891911327859422714384318523630170992360179526003626788158970247550900879948191680179245801) (1367805347874674188149704656039078348651599577137900310113627621144987458626512294038291007370439608259215216721302249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1367805347874674188149704656039078348651599577137900310113627621144987458626512294038291007370439608259215216721302249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1367805347874674188149704656039078348651599577137900310113627621144987458626512294038291007370439608259215216721302249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1365167940976593891911327859422714384318523630170992360179526003626788158970247550900879948191680179245801 : Int) * 1367805347874674188149704656039078348651599577137900310113627621144987458626512294038291007370439608259215216721302249 = (1365167940976593891911327859422714384318523630170992360179526003626788158970247550900879948191680179245801 : Int) * 1367805347874674188149704656039078348651599577137900310113627621144987458626512294038291007370439608259215216721302249 := rfl
  have hBridge19 : (q11EdgeS004G006082F01LogP4 * (q11EdgeS004G006082F01LogY ^ 2)) = q11EdgeS004G006082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F01LogY ^ 2) 4 q11EdgeS004G006082F01LogP4 q11EdgeS004G006082F01LogP5 q11EdgeS004G006082F01LogP4_exact hBridge19
theorem q11EdgeS004G006082F01LogP6_exact : (q11EdgeS004G006082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082F01LogP6 := by
  have hBridge1 : q11EdgeS004G006082F01LogP6 = N3.frac (1452858428195353354347465589774576125829403054686731659477745880393485110441329491452839582043545735772855237121014081895547761) (365787749797997555132545956065252819857039781848080611394792236194013702932813274795308010863493323866953170874416348414397203791198707794801) := rfl
  have hBridge2 : q11EdgeS004G006082F01LogP5 = N3.frac (1365167940976593891911327859422714384318523630170992360179526003626788158970247550900879948191680179245801) (1367805347874674188149704656039078348651599577137900310113627621144987458626512294038291007370439608259215216721302249) := rfl
  have hBridge3 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hInt4 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge8 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge10 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge9.trans hBridge8
  have hInt11 : (1367805347874674188149704656039078348651599577137900310113627621144987458626512294038291007370439608259215216721302249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (365787749797997555132545956065252819857039781848080611394792236194013702932813274795308010863493323866953170874416348414397203791198707794801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1365167940976593891911327859422714384318523630170992360179526003626788158970247550900879948191680179245801 : Int) * (1064234212206908933961 : Int) * (365787749797997555132545956065252819857039781848080611394792236194013702932813274795308010863493323866953170874416348414397203791198707794801 : Int) = (1452858428195353354347465589774576125829403054686731659477745880393485110441329491452839582043545735772855237121014081895547761 : Int) * 1367805347874674188149704656039078348651599577137900310113627621144987458626512294038291007370439608259215216721302249 * 267426758029837028165449 := rfl
  have hBridge15 : (q11EdgeS004G006082F01LogP5 * (q11EdgeS004G006082F01LogY ^ 2)) = N3.frac (1452858428195353354347465589774576125829403054686731659477745880393485110441329491452839582043545735772855237121014081895547761) (365787749797997555132545956065252819857039781848080611394792236194013702932813274795308010863493323866953170874416348414397203791198707794801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (365787749797997555132545956065252819857039781848080611394792236194013702932813274795308010863493323866953170874416348414397203791198707794801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (365787749797997555132545956065252819857039781848080611394792236194013702932813274795308010863493323866953170874416348414397203791198707794801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1452858428195353354347465589774576125829403054686731659477745880393485110441329491452839582043545735772855237121014081895547761 : Int) * 365787749797997555132545956065252819857039781848080611394792236194013702932813274795308010863493323866953170874416348414397203791198707794801 = (1452858428195353354347465589774576125829403054686731659477745880393485110441329491452839582043545735772855237121014081895547761 : Int) * 365787749797997555132545956065252819857039781848080611394792236194013702932813274795308010863493323866953170874416348414397203791198707794801 := rfl
  have hBridge19 : (q11EdgeS004G006082F01LogP5 * (q11EdgeS004G006082F01LogY ^ 2)) = q11EdgeS004G006082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F01LogY ^ 2) 5 q11EdgeS004G006082F01LogP5 q11EdgeS004G006082F01LogP6 q11EdgeS004G006082F01LogP5_exact hBridge19
def q11EdgeS004G006082F01LogPositive : QI := ⟨((2909586871359 : Rat) / 1099511627776), ((2909586871361 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082F01LogPositive_exact : logPos q11EdgeS004G006082F01LogArgument q11EdgeS004G006082F01LogK = q11EdgeS004G006082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082F01LogArgument q11EdgeS004G006082F01LogK q11EdgeS004G006082F01LogDown q11EdgeS004G006082F01LogUp q11EdgeS004G006082F01LogY q11EdgeS004G006082F01LogH0 q11EdgeS004G006082F01LogP6 q11EdgeS004G006082F01LogPositive
    q11EdgeS004G006082F01LogDown_exact q11EdgeS004G006082F01LogUp_exact q11EdgeS004G006082F01LogY_exact q11EdgeS004G006082F01LogH0_exact q11EdgeS004G006082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F01LogDown = N3.frac (242255304163) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G006082F01LogUp = N3.frac (969021216653) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G006082F01LogY = N3.frac (-32622602781) (517133211107) := rfl
  have hBridge7 : q11EdgeS004G006082F01LogH0 = N3.frac (527305279424470260456510043064065024161009592714607427420119779322137552618596719650281551632108603620074661806149721068) (526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865) := rfl
  have hBridge8 : q11EdgeS004G006082F01LogP6 = N3.frac (1452858428195353354347465589774576125829403054686731659477745880393485110441329491452839582043545735772855237121014081895547761) (365787749797997555132545956065252819857039781848080611394792236194013702932813274795308010863493323866953170874416348414397203791198707794801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (242255304163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242255304162 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (517133211107 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517133211106 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-32622602781 : Int) * 1 < (0 : Int) * 517133211107 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32622602780 rfl
  have hBridge16 : q11EdgeS004G006082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G006082F01LogY) = N3.frac (32622602781) (517133211107) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-32622602781) (517133211107))
  have hInt18 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-32622602781 : Int) * (527305279424470260456510043064065024161009592714607427420119779322137552618596719650281551632108603620074661806149721068 : Int) * (272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555 : Int) = (-17202070674988705598220338860416197418359783731059229601078855168267470818919967178780752293706621221350274329664934373415311090108 : Int) * 517133211107 * 526605058931749562437636292575045164230865837198091619393746634140820171571207233204742037837619249179797858437701365865 := rfl
  have hBridge22 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogH0) = N3.frac (-17202070674988705598220338860416197418359783731059229601078855168267470818919967178780752293706621221350274329664934373415311090108) (272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17202070674988705598220338860416197418359783731059229601078855168267470818919967178780752293706621221350274329664934373415311090108 : Int) * (272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555 : Int) = (-34404141349977411196440677720832394836719567462118459202157710336534941637839934357561504587413242442700548659329868746830622180216 : Int) * 1 * 272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogH0)) = N3.frac (-34404141349977411196440677720832394836719567462118459202157710336534941637839934357561504587413242442700548659329868746830622180216) (272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (365787749797997555132545956065252819857039781848080611394792236194013702932813274795308010863493323866953170874416348414397203791198707794801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189160993636642366284228759264271533558457595066540697415176723200123494448405312272134019794959142410774215694682593289994533906304462106634431970054707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32622602781 : Int) * (1452858428195353354347465589774576125829403054686731659477745880393485110441329491452839582043545735772855237121014081895547761 : Int) * (189160993636642366284228759264271533558457595066540697415176723200123494448405312272134019794959142410774215694682593289994533906304462106634431970054707 : Int) = (47396023400045023148813309389281892285578490023393267318279457765335800738165407605206720279520652782924238442814408421585858139516923341 : Int) * 517133211107 * 365787749797997555132545956065252819857039781848080611394792236194013702932813274795308010863493323866953170874416348414397203791198707794801 := rfl
  have hBridge32 : ((-q11EdgeS004G006082F01LogY) * q11EdgeS004G006082F01LogP6) = N3.frac (47396023400045023148813309389281892285578490023393267318279457765335800738165407605206720279520652782924238442814408421585858139516923341) (189160993636642366284228759264271533558457595066540697415176723200123494448405312272134019794959142410774215694682593289994533906304462106634431970054707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (517133211107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-32622602781 : Int) * (-32622602781 : Int) * (267426758029837028165449 : Int) = (1064234212206908933961 : Int) * 517133211107 * 517133211107 := rfl
  have hBridge37 : (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) = N3.frac (1064234212206908933961) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G006082F01LogY ^ 2) = (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogY) := pow_two q11EdgeS004G006082F01LogY
  have hBridge39 : (q11EdgeS004G006082F01LogY ^ 2) = N3.frac (1064234212206908933961) (267426758029837028165449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 267426758029837028165449 - (1064234212206908933961 : Int) * 1) * (267426758029837028165449 : Int) = (266362523817630119231488 : Int) * 1 * 267426758029837028165449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G006082F01LogY ^ 2)) = N3.frac (266362523817630119231488) (267426758029837028165449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (189160993636642366284228759264271533558457595066540697415176723200123494448405312272134019794959142410774215694682593289994533906304462106634431970054707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (267426758029837028165449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (188408220793243099192122801502691001685292866573460628538873201621845152517896221969047479190428322704011234651570766034551676452390450577683383303798784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (266362523817630119231488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (47396023400045023148813309389281892285578490023393267318279457765335800738165407605206720279520652782924238442814408421585858139516923341 : Int) * 267426758029837028165449 * (188408220793243099192122801502691001685292866573460628538873201621845152517896221969047479190428322704011234651570766034551676452390450577683383303798784 : Int) = (47396023400045023148813309389281892285578490023393267318279457765335800738165407605206720279520652782924238442814408421585858139516923341 : Int) * 189160993636642366284228759264271533558457595066540697415176723200123494448405312272134019794959142410774215694682593289994533906304462106634431970054707 * (266362523817630119231488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G006082F01LogY) * q11EdgeS004G006082F01LogP6) / ((1 : Rat) - (q11EdgeS004G006082F01LogY ^ 2))) = N3.frac (47396023400045023148813309389281892285578490023393267318279457765335800738165407605206720279520652782924238442814408421585858139516923341) (188408220793243099192122801502691001685292866573460628538873201621845152517896221969047479190428322704011234651570766034551676452390450577683383303798784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (188408220793243099192122801502691001685292866573460628538873201621845152517896221969047479190428322704011234651570766034551676452390450577683383303798784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (94204110396621549596061400751345500842646433286730314269436600810922576258948110984523739595214161352005617325785383017275838226195225288841691651899392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (47396023400045023148813309389281892285578490023393267318279457765335800738165407605206720279520652782924238442814408421585858139516923341 : Int) * (94204110396621549596061400751345500842646433286730314269436600810922576258948110984523739595214161352005617325785383017275838226195225288841691651899392 : Int) = (47396023400045023148813309389281892285578490023393267318279457765335800738165407605206720279520652782924238442814408421585858139516923341 : Int) * 1 * 188408220793243099192122801502691001685292866573460628538873201621845152517896221969047479190428322704011234651570766034551676452390450577683383303798784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G006082F01LogY) * q11EdgeS004G006082F01LogP6) / ((1 : Rat) - (q11EdgeS004G006082F01LogY ^ 2)))) = N3.frac (47396023400045023148813309389281892285578490023393267318279457765335800738165407605206720279520652782924238442814408421585858139516923341) (94204110396621549596061400751345500842646433286730314269436600810922576258948110984523739595214161352005617325785383017275838226195225288841691651899392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G006082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G006082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G006082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G006082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((969021216653 : Int) * 274877906944 - (242255304163 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G006082F01LogUp - q11EdgeS004G006082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (969021216652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (242255304163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (969021216652 : Int) = (1 : Int) * 1099511627776 * (242255304163 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G006082F01LogUp - q11EdgeS004G006082F01LogDown) / q11EdgeS004G006082F01LogDown) = N3.frac (1) (969021216652) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (94204110396621549596061400751345500842646433286730314269436600810922576258948110984523739595214161352005617325785383017275838226195225288841691651899392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-34404141349977411196440677720832394836719567462118459202157710336534941637839934357561504587413242442700548659329868746830622180216 : Int) * 94204110396621549596061400751345500842646433286730314269436600810922576258948110984523739595214161352005617325785383017275838226195225288841691651899392 - (47396023400045023148813309389281892285578490023393267318279457765335800738165407605206720279520652782924238442814408421585858139516923341 : Int) * 272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555) * (36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920 : Int) = (-4581986959879253964134701404449962799727763076688847271519797902093096425256477461794977939264406790005974599909115564298644698226517104299571010494406989 : Int) * 272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555 * 94204110396621549596061400751345500842646433286730314269436600810922576258948110984523739595214161352005617325785383017275838226195225288841691651899392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F01LogY) * q11EdgeS004G006082F01LogP6) / ((1 : Rat) - (q11EdgeS004G006082F01LogY ^ 2))))) = N3.frac (-4581986959879253964134701404449962799727763076688847271519797902093096425256477461794977939264406790005974599909115564298644698226517104299571010494406989) (36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G006082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3458841562528543147514690331389238150064361268557660197614010935993689714402677796272434210220093929340568797152268644490356227596775220508961800192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4581986959879253964134701404449962799727763076688847271519797902093096425256477461794977939264406790005974599909115564298644698226517104299571010494406989 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920) * (3458841562528543147514690331389238150064361268557660197614010935993689714402677796272434210220093929340568797152268644490356227596775220508961800192000000000000000000000 : Int) = (9152972780106341927721486147951979025431494538238547557805540950847658308150135804631481689335108350464917289017818022776407903796757993179605185145550798952416343704131 : Int) * 36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F01LogY) * q11EdgeS004G006082F01LogP6) / ((1 : Rat) - (q11EdgeS004G006082F01LogY ^ 2))))) + ((q11EdgeS004G006082F01LogK : Rat) * L2.lo)) = N3.frac (9152972780106341927721486147951979025431494538238547557805540950847658308150135804631481689335108350464917289017818022776407903796757993179605185145550798952416343704131) (3458841562528543147514690331389238150064361268557660197614010935993689714402677796272434210220093929340568797152268644490356227596775220508961800192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (94204110396621549596061400751345500842646433286730314269436600810922576258948110984523739595214161352005617325785383017275838226195225288841691651899392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-34404141349977411196440677720832394836719567462118459202157710336534941637839934357561504587413242442700548659329868746830622180216 : Int) * 94204110396621549596061400751345500842646433286730314269436600810922576258948110984523739595214161352005617325785383017275838226195225288841691651899392 + (47396023400045023148813309389281892285578490023393267318279457765335800738165407605206720279520652782924238442814408421585858139516923341 : Int) * 272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555) * (36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920 : Int) = (-4581986959879217469196683369782138213479533329631787376082479889277261350073998153228409551900550780831359369006472712635043731132032483188803582463434419 : Int) * 272324965110566622376917046410295647554259828273155006789473873508815451351257070011713244406558936972383242527050321641687288662555 * 94204110396621549596061400751345500842646433286730314269436600810922576258948110984523739595214161352005617325785383017275838226195225288841691651899392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F01LogY) * q11EdgeS004G006082F01LogP6) / ((1 : Rat) - (q11EdgeS004G006082F01LogY ^ 2))))) = N3.frac (-4581986959879217469196683369782138213479533329631787376082479889277261350073998153228409551900550780831359369006472712635043731132032483188803582463434419) (36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (969021216652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4581986959879217469196683369782138213479533329631787376082479889277261350073998153228409551900550780831359369006472712635043731132032483188803582463434419 : Int) * 969021216652 + (1 : Int) * 36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920) * (36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920 : Int) = (-4581986959841789410987588180433720917491145041505813348949047028192479006273460453028309451926499877738360151016299551616415970274517989266736852709793459 : Int) * 36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920 * 969021216652 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F01LogY) * q11EdgeS004G006082F01LogP6) / ((1 : Rat) - (q11EdgeS004G006082F01LogY ^ 2))))) + ((q11EdgeS004G006082F01LogUp - q11EdgeS004G006082F01LogDown) / q11EdgeS004G006082F01LogDown)) = N3.frac (-4581986959841789410987588180433720917491145041505813348949047028192479006273460453028309451926499877738360151016299551616415970274517989266736852709793459) (36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G006082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3458841562528543147514690331389238150064361268557660197614010935993689714402677796272434210220093929340568797152268644490356227596775220508961800192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4581986959841789410987588180433720917491145041505813348949047028192479006273460453028309451926499877738360151016299551616415970274517989266736852709793459 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920) * (3458841562528543147514690331389238150064361268557660197614010935993689714402677796272434210220093929340568797152268644490356227596775220508961800192000000000000000000000 : Int) = (9152972780109914825946525396802519097740469051515611499176354929153683060095435847166833371499938272490958416019527562300898010249099893516770917400814525849161663561149 : Int) * 36268582502699296594483639289268017824418876815391170993733091312205191859695022729041639744157452120522162670427372461651197717085161736204051285981265920 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F01LogY) * q11EdgeS004G006082F01LogP6) / ((1 : Rat) - (q11EdgeS004G006082F01LogY ^ 2))))) + ((q11EdgeS004G006082F01LogUp - q11EdgeS004G006082F01LogDown) / q11EdgeS004G006082F01LogDown)) + ((q11EdgeS004G006082F01LogK : Rat) * L2.hi)) = N3.frac (9152972780109914825946525396802519097740469051515611499176354929153683060095435847166833371499938272490958416019527562300898010249099893516770917400814525849161663561149) (3458841562528543147514690331389238150064361268557660197614010935993689714402677796272434210220093929340568797152268644490356227596775220508961800192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3458841562528543147514690331389238150064361268557660197614010935993689714402677796272434210220093929340568797152268644490356227596775220508961800192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2909586871359 : Int) * 3458841562528543147514690331389238150064361268557660197614010935993689714402677796272434210220093929340568797152268644490356227596775220508961800192000000000000000000000 ≤ (9152972780106341927721486147951979025431494538238547557805540950847658308150135804631481689335108350464917289017818022776407903796757993179605185145550798952416343704131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245297616382715505976085844462812645739988203568029377644735496500495197771305926140122899877114329418908438866687893022442514199307202508648939340609634595365145542656 rfl
  have hInt115 : (9152972780106341927721486147951979025431494538238547557805540950847658308150135804631481689335108350464917289017818022776407903796757993179605185145550798952416343704131 : Int) * 1099511627776 < ((2909586871359 : Int)+1) * 3458841562528543147514690331389238150064361268557660197614010935993689714402677796272434210220093929340568797152268644490356227596775220508961800192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3213543946145827641538604486926425504324373064989630819969275439493194516631371870132311310342979599921660358285580751467913713397468018000312860851390365404634854457343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F01LogY) * q11EdgeS004G006082F01LogP6) / ((1 : Rat) - (q11EdgeS004G006082F01LogY ^ 2))))) + ((q11EdgeS004G006082F01LogK : Rat) * L2.lo))) = N3.frac (2909586871359) 1099511627776 := root129_rdn_cert (2909586871359 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3458841562528543147514690331389238150064361268557660197614010935993689714402677796272434210220093929340568797152268644490356227596775220508961800192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2909586871361 : Int)-1) * 3458841562528543147514690331389238150064361268557660197614010935993689714402677796272434210220093929340568797152268644490356227596775220508961800192000000000000000000000 < (9152972780109914825946525396802519097740469051515611499176354929153683060095435847166833371499938272490958416019527562300898010249099893516770917400814525849161663561149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 714899197145058023607047354230884402237525197668275285382350639630277764135194211539623794700655810849541779033945210354049693608789484271695043557369347095001902874623 rfl
  have hInt119 : (9152972780109914825946525396802519097740469051515611499176354929153683060095435847166833371499938272490958416019527562300898010249099893516770917400814525849161663561149 : Int) * 1099511627776 ≤ (2909586871361 : Int) * 3458841562528543147514690331389238150064361268557660197614010935993689714402677796272434210220093929340568797152268644490356227596775220508961800192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2743942365383485123907642977158353747826836070889384912231660296363411950267483584732810415519438118491027018118323434136306533987985736237266756634630652904998097125376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F01LogY) * q11EdgeS004G006082F01LogP6) / ((1 : Rat) - (q11EdgeS004G006082F01LogY ^ 2))))) + ((q11EdgeS004G006082F01LogUp - q11EdgeS004G006082F01LogDown) / q11EdgeS004G006082F01LogDown)) + ((q11EdgeS004G006082F01LogK : Rat) * L2.hi))) = N3.frac (2909586871361) 1099511627776 := root129_rup_cert (2909586871361 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G006082F01LogPositive.lo = N3.frac (2909586871359) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G006082F01LogPositive.hi = N3.frac (2909586871361) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2909586871359 : Int) * 1099511627776 = (2909586871359 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F01LogY) * q11EdgeS004G006082F01LogP6) / ((1 : Rat) - (q11EdgeS004G006082F01LogY ^ 2))))) + ((q11EdgeS004G006082F01LogK : Rat) * L2.lo))) = q11EdgeS004G006082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2909586871361 : Int) * 1099511627776 = (2909586871361 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G006082F01LogY * q11EdgeS004G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F01LogY) * q11EdgeS004G006082F01LogP6) / ((1 : Rat) - (q11EdgeS004G006082F01LogY ^ 2))))) + ((q11EdgeS004G006082F01LogUp - q11EdgeS004G006082F01LogDown) / q11EdgeS004G006082F01LogDown)) + ((q11EdgeS004G006082F01LogK : Rat) * L2.hi))) = q11EdgeS004G006082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G006082F01LogValue : QI := ⟨((2909586871359 : Rat) / 1099511627776), ((2909586871361 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082F01LogValue_exact : logI q11EdgeS004G006082F01LogArgument = q11EdgeS004G006082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082F01LogArgument q11EdgeS004G006082F01LogK q11EdgeS004G006082F01LogPositive q11EdgeS004G006082F01LogValue q11EdgeS004G006082F01LogK_exact q11EdgeS004G006082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F01LogArgument = N3.frac (25987474850116629477268117584515131980178921) (1842937639238312068403657790713748025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt7 : (0 : Int) * 1842937639238312068403657790713748025000000 < (25987474850116629477268117584515131980178921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25987474850116629477268117584515131980178920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082F01LogPositive.lo = N3.frac (2909586871359) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G006082F01LogPositive.hi = N3.frac (2909586871361) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G006082F01LogValue.lo = N3.frac (2909586871359) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G006082F01LogValue.hi = N3.frac (2909586871361) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2909586871359 : Int) * 1099511627776 = (2909586871359 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G006082F01LogPositive.lo = q11EdgeS004G006082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2909586871361 : Int) * 1099511627776 = (2909586871361 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G006082F01LogPositive.hi = q11EdgeS004G006082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082F01AtanMagnitude : Rat := ((5028168820822396111661 : Rat) / 839638707675000000000)
def q11EdgeS004G006082F01AtanReduced : Rat := ((839638707675000000000 : Rat) / 5028168820822396111661)
def q11EdgeS004G006082F01AtanRatio : Rat := ((-1669613990122396111661 : Rat) / 20952313990964584446644)
def q11EdgeS004G006082F01AtanDown : Rat := ((-21904024501 : Rat) / 274877906944)
def q11EdgeS004G006082F01AtanUp : Rat := ((-87616098003 : Rat) / 1099511627776)
def q11EdgeS004G006082F01AtanIndex : Nat := 1
theorem q11EdgeS004G006082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082F01AtanArgument = q11EdgeS004G006082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082F01AtanArgument = N3.frac (5028168820822396111661) (839638707675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (0 : Int) * 839638707675000000000 ≤ (5028168820822396111661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028168820822396111661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082F01AtanMagnitude = N3.frac (5028168820822396111661) (839638707675000000000) := rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5028168820822396111661 : Int) * 839638707675000000000 = (5028168820822396111661 : Int) * 839638707675000000000 := rfl
  have hBridge11 : q11EdgeS004G006082F01AtanArgument = q11EdgeS004G006082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082F01AtanMagnitude = q11EdgeS004G006082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G006082F01AtanMagnitude = N3.frac (5028168820822396111661) (839638707675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (1 : Int) * 839638707675000000000 < (5028168820822396111661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4188530113147396111660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5028168820822396111661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5028168820822396111661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 839638707675000000000 * (5028168820822396111661 : Int) = (839638707675000000000 : Int) * 1 * (5028168820822396111661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082F01AtanMagnitude) = N3.frac (839638707675000000000) (5028168820822396111661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082F01AtanReduced = N3.frac (839638707675000000000) (5028168820822396111661) := rfl
  have hInt14 : (5028168820822396111661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5028168820822396111661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (839638707675000000000 : Int) * 5028168820822396111661 = (839638707675000000000 : Int) * 5028168820822396111661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082F01AtanMagnitude) = q11EdgeS004G006082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082F01AtanIndex_exact : atIdx q11EdgeS004G006082F01AtanReduced = q11EdgeS004G006082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G006082F01AtanReduced = N3.frac (839638707675000000000) (5028168820822396111661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5028168820822396111661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5028168820822396111660 rfl
  have hInt12 : (1 : Int) * 5028168820822396111661 ≤ (839638707675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1688940840577603888339 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5028168820822396111661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5028168820822396111660 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (839638707675000000000 : Int) * 8 < (3 : Int) * 5028168820822396111661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8367396801067188334982 rfl
  have hBridge25 : q11EdgeS004G006082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G006082F01AtanIndex]
theorem q11EdgeS004G006082F01AtanRatio_exact : (q11EdgeS004G006082F01AtanReduced - (q11EdgeS004G006082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082F01AtanReduced * ((q11EdgeS004G006082F01AtanIndex : Rat) / 4)) = q11EdgeS004G006082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G006082F01AtanReduced = N3.frac (839638707675000000000) (5028168820822396111661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G006082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G006082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G006082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5028168820822396111661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20112675283289584446644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((839638707675000000000 : Int) * 4 - (1 : Int) * 5028168820822396111661) * (20112675283289584446644 : Int) = (-1669613990122396111661 : Int) * 5028168820822396111661 * 4 := rfl
  have hBridge16 : (q11EdgeS004G006082F01AtanReduced - ((q11EdgeS004G006082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1669613990122396111661) (20112675283289584446644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5028168820822396111661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5028168820822396111661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (839638707675000000000 : Int) * (1 : Int) * (5028168820822396111661 : Int) = (209909676918750000000 : Int) * 5028168820822396111661 * 4 := rfl
  have hBridge22 : (q11EdgeS004G006082F01AtanReduced * ((q11EdgeS004G006082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (209909676918750000000) (5028168820822396111661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5028168820822396111661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5028168820822396111661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5028168820822396111661 + (209909676918750000000 : Int) * 1) * (5028168820822396111661 : Int) = (5238078497741146111661 : Int) * 1 * 5028168820822396111661 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082F01AtanReduced * ((q11EdgeS004G006082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5238078497741146111661) (5028168820822396111661) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20112675283289584446644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5028168820822396111661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20952313990964584446644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5238078497741146111661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1669613990122396111661 : Int) * 5028168820822396111661 * (20952313990964584446644 : Int) = (-1669613990122396111661 : Int) * 20112675283289584446644 * (5238078497741146111661 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082F01AtanReduced - ((q11EdgeS004G006082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082F01AtanReduced * ((q11EdgeS004G006082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1669613990122396111661) (20952313990964584446644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082F01AtanRatio = N3.frac (-1669613990122396111661) (20952313990964584446644) := rfl
  have hInt35 : (20952313990964584446644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20952313990964584446644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1669613990122396111661 : Int) * 20952313990964584446644 = (-1669613990122396111661 : Int) * 20952313990964584446644 := rfl
  have hBridge38 : ((q11EdgeS004G006082F01AtanReduced - ((q11EdgeS004G006082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082F01AtanReduced * ((q11EdgeS004G006082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082F01AtanDown_exact : rdn q11EdgeS004G006082F01AtanRatio = q11EdgeS004G006082F01AtanDown := by
  have hBridge1 : q11EdgeS004G006082F01AtanRatio = N3.frac (-1669613990122396111661) (20952313990964584446644) := rfl
  have hInt2 : 0 < (20952313990964584446644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-87616098004 : Int) * 20952313990964584446644 ≤ (-1669613990122396111661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5875267164455647802640 rfl
  have hInt4 : (-1669613990122396111661 : Int) * 1099511627776 < ((-87616098004 : Int)+1) * 20952313990964584446644 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15077046826508936644003 rfl
  have hBridge5 : (rdn q11EdgeS004G006082F01AtanRatio) = N3.frac (-87616098004) 1099511627776 := root129_rdn_cert (-87616098004 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-87616098004 : Int) * 274877906944 = (-21904024501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082F01AtanRatio) = q11EdgeS004G006082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082F01AtanUp_exact : rup q11EdgeS004G006082F01AtanRatio = q11EdgeS004G006082F01AtanUp := by
  have hBridge1 : q11EdgeS004G006082F01AtanRatio = N3.frac (-1669613990122396111661) (20952313990964584446644) := rfl
  have hInt2 : 0 < (20952313990964584446644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-87616098003 : Int)-1) * 20952313990964584446644 < (-1669613990122396111661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5875267164455647802639 rfl
  have hInt4 : (-1669613990122396111661 : Int) * 1099511627776 ≤ (-87616098003 : Int) * 20952313990964584446644 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15077046826508936644004 rfl
  have hBridge5 : (rup q11EdgeS004G006082F01AtanRatio) = N3.frac (-87616098003) 1099511627776 := root129_rup_cert (-87616098003 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082F01AtanUp = N3.frac (-87616098003) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-87616098003 : Int) * 1099511627776 = (-87616098003 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082F01AtanRatio) = q11EdgeS004G006082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082F01AtanH0 : Rat := ((8515004190011522063196906837844025384511595187830028754003411019547635626250947281191861377338930360446002246300128893 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G006082F01AtanH1 : Rat := ((37501648744263029061893885139837445340107483022036167036233192960256615709461071098732628537947 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G006082F01AtanH2 : Rat := ((297582697901928148559633744345197253020174975125058861998813328634603533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G006082F01AtanH3 : Rat := ((562413213305015832684574208309135011985028935695 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G006082F01AtanH4 : Rat := ((826818424380993882919487 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G006082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082F01AtanP1 : Rat := ((479786289340408299001 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G006082F01AtanP2 : Rat := ((230194883439037990160862204606754217598001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G006082F01AtanP3 : Rat := ((110444348950363843739514977499110187830179422936507140427897001 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G006082F01AtanP4 : Rat := ((52989684361512286748024009541637034240369635565209231942350734281370346398039196001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G006082F01AtanP5 : Rat := ((25423724033129442804840605904739230629129337946824776710403868597441049083024360466542100281426051495001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G006082F01AtanP6 : Rat := ((12197954215069735072360662539593032041231578497469295963242203834600097124795937944565816327352728003863637425270123464794001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G006082F01AtanH6_exact : hsum (-q11EdgeS004G006082F01AtanDown ^ 2) 6 0 = q11EdgeS004G006082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21904024501 : Int) * (-21904024501 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01AtanDown ^ 2) = (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) := pow_two q11EdgeS004G006082F01AtanDown
  have hBridge8 : (q11EdgeS004G006082F01AtanDown ^ 2) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F01AtanDown ^ 2)) = N3.frac (-479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082F01AtanH5_exact : hsum (-q11EdgeS004G006082F01AtanDown ^ 2) 5 1 = q11EdgeS004G006082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21904024501 : Int) * (-21904024501 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01AtanDown ^ 2) = (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) := pow_two q11EdgeS004G006082F01AtanDown
  have hBridge8 : (q11EdgeS004G006082F01AtanDown ^ 2) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F01AtanDown ^ 2)) = N3.frac (-479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-479786289340408299001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH6)) = q11EdgeS004G006082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F01AtanDown ^ 2) 5 0 q11EdgeS004G006082F01AtanH6 q11EdgeS004G006082F01AtanH5 q11EdgeS004G006082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c4eb9db3a3923f68 : q11EdgeS004G006082F01AtanH4 = N3.frac (826818424380993882919487) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanH4_exact : hsum (-q11EdgeS004G006082F01AtanDown ^ 2) 4 2 = q11EdgeS004G006082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21904024501 : Int) * (-21904024501 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01AtanDown ^ 2) = (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) := pow_two q11EdgeS004G006082F01AtanDown
  have hBridge8 : (q11EdgeS004G006082F01AtanDown ^ 2) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F01AtanDown ^ 2)) = N3.frac (-479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F01AtanH4 = N3.frac (826818424380993882919487) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c4eb9db3a3923f68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-479786289340408299001 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-479786289340408299001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH5) = N3.frac (-479786289340408299001) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-479786289340408299001 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826818424380993882919487 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH5)) = N3.frac (826818424380993882919487) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826818424380993882919487 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826818424380993882919487 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH5)) = q11EdgeS004G006082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F01AtanDown ^ 2) 4 1 q11EdgeS004G006082F01AtanH5 q11EdgeS004G006082F01AtanH4 q11EdgeS004G006082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7eeac576f5a027ee : q11EdgeS004G006082F01AtanH3 = N3.frac (562413213305015832684574208309135011985028935695) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanH3_exact : hsum (-q11EdgeS004G006082F01AtanDown ^ 2) 3 3 = q11EdgeS004G006082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21904024501 : Int) * (-21904024501 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01AtanDown ^ 2) = (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) := pow_two q11EdgeS004G006082F01AtanDown
  have hBridge8 : (q11EdgeS004G006082F01AtanDown ^ 2) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F01AtanDown ^ 2)) = N3.frac (-479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F01AtanH3 = N3.frac (562413213305015832684574208309135011985028935695) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7eeac576f5a027ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F01AtanH4 = N3.frac (826818424380993882919487) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c4eb9db3a3923f68
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-479786289340408299001 : Int) * (826818424380993882919487 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-396696143792040030643862227552151717505532487 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH4) = N3.frac (-396696143792040030643862227552151717505532487) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-396696143792040030643862227552151717505532487 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562413213305015832684574208309135011985028935695 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH4)) = N3.frac (562413213305015832684574208309135011985028935695) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562413213305015832684574208309135011985028935695 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562413213305015832684574208309135011985028935695 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH4)) = q11EdgeS004G006082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F01AtanDown ^ 2) 3 2 q11EdgeS004G006082F01AtanH4 q11EdgeS004G006082F01AtanH3 q11EdgeS004G006082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e18056cf7eb9e804 : q11EdgeS004G006082F01AtanH2 = N3.frac (297582697901928148559633744345197253020174975125058861998813328634603533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanH2_exact : hsum (-q11EdgeS004G006082F01AtanDown ^ 2) 2 4 = q11EdgeS004G006082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21904024501 : Int) * (-21904024501 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01AtanDown ^ 2) = (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) := pow_two q11EdgeS004G006082F01AtanDown
  have hBridge8 : (q11EdgeS004G006082F01AtanDown ^ 2) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F01AtanDown ^ 2)) = N3.frac (-479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F01AtanH2 = N3.frac (297582697901928148559633744345197253020174975125058861998813328634603533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e18056cf7eb9e804
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F01AtanH3 = N3.frac (562413213305015832684574208309135011985028935695) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7eeac576f5a027ee
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-479786289340408299001 : Int) * (562413213305015832684574208309135011985028935695 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-269838148687629096726823787935282377822736446414201134332700361740695 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH3) = N3.frac (-269838148687629096726823787935282377822736446414201134332700361740695) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-269838148687629096726823787935282377822736446414201134332700361740695 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297582697901928148559633744345197253020174975125058861998813328634603533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH3)) = N3.frac (297582697901928148559633744345197253020174975125058861998813328634603533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297582697901928148559633744345197253020174975125058861998813328634603533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297582697901928148559633744345197253020174975125058861998813328634603533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH3)) = q11EdgeS004G006082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F01AtanDown ^ 2) 2 3 q11EdgeS004G006082F01AtanH3 q11EdgeS004G006082F01AtanH2 q11EdgeS004G006082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_46d0d5afa7026aef : q11EdgeS004G006082F01AtanH1 = N3.frac (37501648744263029061893885139837445340107483022036167036233192960256615709461071098732628537947) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanH1_exact : hsum (-q11EdgeS004G006082F01AtanDown ^ 2) 1 5 = q11EdgeS004G006082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21904024501 : Int) * (-21904024501 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01AtanDown ^ 2) = (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) := pow_two q11EdgeS004G006082F01AtanDown
  have hBridge8 : (q11EdgeS004G006082F01AtanDown ^ 2) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F01AtanDown ^ 2)) = N3.frac (-479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F01AtanH1 = N3.frac (37501648744263029061893885139837445340107483022036167036233192960256615709461071098732628537947) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_46d0d5afa7026aef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F01AtanH2 = N3.frac (297582697901928148559633744345197253020174975125058861998813328634603533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e18056cf7eb9e804
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-479786289340408299001 : Int) * (297582697901928148559633744345197253020174975125058861998813328634603533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-142776098398273812346991181967863076123652892910334875522682543812350710165391231536554970533 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH2) = N3.frac (-142776098398273812346991181967863076123652892910334875522682543812350710165391231536554970533) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-142776098398273812346991181967863076123652892910334875522682543812350710165391231536554970533 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37501648744263029061893885139837445340107483022036167036233192960256615709461071098732628537947 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH2)) = N3.frac (37501648744263029061893885139837445340107483022036167036233192960256615709461071098732628537947) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37501648744263029061893885139837445340107483022036167036233192960256615709461071098732628537947 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37501648744263029061893885139837445340107483022036167036233192960256615709461071098732628537947 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH2)) = q11EdgeS004G006082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F01AtanDown ^ 2) 1 4 q11EdgeS004G006082F01AtanH2 q11EdgeS004G006082F01AtanH1 q11EdgeS004G006082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f68d3fa9865aad2a : q11EdgeS004G006082F01AtanH0 = N3.frac (8515004190011522063196906837844025384511595187830028754003411019547635626250947281191861377338930360446002246300128893) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanH0_exact : hsum (-q11EdgeS004G006082F01AtanDown ^ 2) 0 6 = q11EdgeS004G006082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21904024501 : Int) * (-21904024501 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F01AtanDown ^ 2) = (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) := pow_two q11EdgeS004G006082F01AtanDown
  have hBridge8 : (q11EdgeS004G006082F01AtanDown ^ 2) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F01AtanDown ^ 2)) = N3.frac (-479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F01AtanH0 = N3.frac (8515004190011522063196906837844025384511595187830028754003411019547635626250947281191861377338930360446002246300128893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f68d3fa9865aad2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F01AtanH1 = N3.frac (37501648744263029061893885139837445340107483022036167036233192960256615709461071098732628537947) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_46d0d5afa7026aef
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-479786289340408299001 : Int) * (37501648744263029061893885139837445340107483022036167036233192960256615709461071098732628537947 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-17992776895157341212272783843325980150985847930144540024141270809328494888917391842540658484584183016183127850690947 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH1) = N3.frac (-17992776895157341212272783843325980150985847930144540024141270809328494888917391842540658484584183016183127850690947) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-17992776895157341212272783843325980150985847930144540024141270809328494888917391842540658484584183016183127850690947 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8515004190011522063196906837844025384511595187830028754003411019547635626250947281191861377338930360446002246300128893 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH1)) = N3.frac (8515004190011522063196906837844025384511595187830028754003411019547635626250947281191861377338930360446002246300128893) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8515004190011522063196906837844025384511595187830028754003411019547635626250947281191861377338930360446002246300128893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8515004190011522063196906837844025384511595187830028754003411019547635626250947281191861377338930360446002246300128893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082F01AtanDown ^ 2)) * q11EdgeS004G006082F01AtanH1)) = q11EdgeS004G006082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F01AtanDown ^ 2) 0 5 q11EdgeS004G006082F01AtanH1 q11EdgeS004G006082F01AtanH0 q11EdgeS004G006082F01AtanH1_exact hBridge33
theorem q11EdgeS004G006082F01AtanP0_exact : (q11EdgeS004G006082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G006082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_02d173442707e422 : q11EdgeS004G006082F01AtanP1 = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanP1_exact : (q11EdgeS004G006082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G006082F01AtanP1 = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_02d173442707e422
  have hBridge2 : q11EdgeS004G006082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21904024501 : Int) * (-21904024501 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F01AtanDown ^ 2) = (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) := pow_two q11EdgeS004G006082F01AtanDown
  have hBridge10 : (q11EdgeS004G006082F01AtanDown ^ 2) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (479786289340408299001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F01AtanP0 * (q11EdgeS004G006082F01AtanDown ^ 2)) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (479786289340408299001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (479786289340408299001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F01AtanP0 * (q11EdgeS004G006082F01AtanDown ^ 2)) = q11EdgeS004G006082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F01AtanDown ^ 2) 0 q11EdgeS004G006082F01AtanP0 q11EdgeS004G006082F01AtanP1 q11EdgeS004G006082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8f8c287c787503b9 : q11EdgeS004G006082F01AtanP2 = N3.frac (230194883439037990160862204606754217598001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanP2_exact : (q11EdgeS004G006082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G006082F01AtanP2 = N3.frac (230194883439037990160862204606754217598001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8f8c287c787503b9
  have hBridge2 : q11EdgeS004G006082F01AtanP1 = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_02d173442707e422
  have hBridge3 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21904024501 : Int) * (-21904024501 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F01AtanDown ^ 2) = (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) := pow_two q11EdgeS004G006082F01AtanDown
  have hBridge10 : (q11EdgeS004G006082F01AtanDown ^ 2) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (479786289340408299001 : Int) * (479786289340408299001 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (230194883439037990160862204606754217598001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F01AtanP1 * (q11EdgeS004G006082F01AtanDown ^ 2)) = N3.frac (230194883439037990160862204606754217598001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (230194883439037990160862204606754217598001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (230194883439037990160862204606754217598001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F01AtanP1 * (q11EdgeS004G006082F01AtanDown ^ 2)) = q11EdgeS004G006082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F01AtanDown ^ 2) 1 q11EdgeS004G006082F01AtanP1 q11EdgeS004G006082F01AtanP2 q11EdgeS004G006082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8929d3044cd338fc : q11EdgeS004G006082F01AtanP3 = N3.frac (110444348950363843739514977499110187830179422936507140427897001) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanP3_exact : (q11EdgeS004G006082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G006082F01AtanP3 = N3.frac (110444348950363843739514977499110187830179422936507140427897001) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8929d3044cd338fc
  have hBridge2 : q11EdgeS004G006082F01AtanP2 = N3.frac (230194883439037990160862204606754217598001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8f8c287c787503b9
  have hBridge3 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21904024501 : Int) * (-21904024501 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F01AtanDown ^ 2) = (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) := pow_two q11EdgeS004G006082F01AtanDown
  have hBridge10 : (q11EdgeS004G006082F01AtanDown ^ 2) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (230194883439037990160862204606754217598001 : Int) * (479786289340408299001 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (110444348950363843739514977499110187830179422936507140427897001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F01AtanP2 * (q11EdgeS004G006082F01AtanDown ^ 2)) = N3.frac (110444348950363843739514977499110187830179422936507140427897001) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110444348950363843739514977499110187830179422936507140427897001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (110444348950363843739514977499110187830179422936507140427897001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F01AtanP2 * (q11EdgeS004G006082F01AtanDown ^ 2)) = q11EdgeS004G006082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F01AtanDown ^ 2) 2 q11EdgeS004G006082F01AtanP2 q11EdgeS004G006082F01AtanP3 q11EdgeS004G006082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_248f43092e37fb1b : q11EdgeS004G006082F01AtanP4 = N3.frac (52989684361512286748024009541637034240369635565209231942350734281370346398039196001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanP4_exact : (q11EdgeS004G006082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G006082F01AtanP4 = N3.frac (52989684361512286748024009541637034240369635565209231942350734281370346398039196001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_248f43092e37fb1b
  have hBridge2 : q11EdgeS004G006082F01AtanP3 = N3.frac (110444348950363843739514977499110187830179422936507140427897001) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8929d3044cd338fc
  have hBridge3 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21904024501 : Int) * (-21904024501 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F01AtanDown ^ 2) = (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) := pow_two q11EdgeS004G006082F01AtanDown
  have hBridge10 : (q11EdgeS004G006082F01AtanDown ^ 2) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110444348950363843739514977499110187830179422936507140427897001 : Int) * (479786289340408299001 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (52989684361512286748024009541637034240369635565209231942350734281370346398039196001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F01AtanP3 * (q11EdgeS004G006082F01AtanDown ^ 2)) = N3.frac (52989684361512286748024009541637034240369635565209231942350734281370346398039196001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52989684361512286748024009541637034240369635565209231942350734281370346398039196001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (52989684361512286748024009541637034240369635565209231942350734281370346398039196001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F01AtanP3 * (q11EdgeS004G006082F01AtanDown ^ 2)) = q11EdgeS004G006082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F01AtanDown ^ 2) 3 q11EdgeS004G006082F01AtanP3 q11EdgeS004G006082F01AtanP4 q11EdgeS004G006082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_de39f7f4894d474b : q11EdgeS004G006082F01AtanP5 = N3.frac (25423724033129442804840605904739230629129337946824776710403868597441049083024360466542100281426051495001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanP5_exact : (q11EdgeS004G006082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G006082F01AtanP5 = N3.frac (25423724033129442804840605904739230629129337946824776710403868597441049083024360466542100281426051495001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_de39f7f4894d474b
  have hBridge2 : q11EdgeS004G006082F01AtanP4 = N3.frac (52989684361512286748024009541637034240369635565209231942350734281370346398039196001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_248f43092e37fb1b
  have hBridge3 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21904024501 : Int) * (-21904024501 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F01AtanDown ^ 2) = (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) := pow_two q11EdgeS004G006082F01AtanDown
  have hBridge10 : (q11EdgeS004G006082F01AtanDown ^ 2) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52989684361512286748024009541637034240369635565209231942350734281370346398039196001 : Int) * (479786289340408299001 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (25423724033129442804840605904739230629129337946824776710403868597441049083024360466542100281426051495001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F01AtanP4 * (q11EdgeS004G006082F01AtanDown ^ 2)) = N3.frac (25423724033129442804840605904739230629129337946824776710403868597441049083024360466542100281426051495001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25423724033129442804840605904739230629129337946824776710403868597441049083024360466542100281426051495001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (25423724033129442804840605904739230629129337946824776710403868597441049083024360466542100281426051495001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F01AtanP4 * (q11EdgeS004G006082F01AtanDown ^ 2)) = q11EdgeS004G006082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F01AtanDown ^ 2) 4 q11EdgeS004G006082F01AtanP4 q11EdgeS004G006082F01AtanP5 q11EdgeS004G006082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_16ce940bb692c219 : q11EdgeS004G006082F01AtanP6 = N3.frac (12197954215069735072360662539593032041231578497469295963242203834600097124795937944565816327352728003863637425270123464794001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanP6_exact : (q11EdgeS004G006082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G006082F01AtanP6 = N3.frac (12197954215069735072360662539593032041231578497469295963242203834600097124795937944565816327352728003863637425270123464794001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_16ce940bb692c219
  have hBridge2 : q11EdgeS004G006082F01AtanP5 = N3.frac (25423724033129442804840605904739230629129337946824776710403868597441049083024360466542100281426051495001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_de39f7f4894d474b
  have hBridge3 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21904024501 : Int) * (-21904024501 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (479786289340408299001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F01AtanDown ^ 2) = (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanDown) := pow_two q11EdgeS004G006082F01AtanDown
  have hBridge10 : (q11EdgeS004G006082F01AtanDown ^ 2) = N3.frac (479786289340408299001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25423724033129442804840605904739230629129337946824776710403868597441049083024360466542100281426051495001 : Int) * (479786289340408299001 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (12197954215069735072360662539593032041231578497469295963242203834600097124795937944565816327352728003863637425270123464794001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F01AtanP5 * (q11EdgeS004G006082F01AtanDown ^ 2)) = N3.frac (12197954215069735072360662539593032041231578497469295963242203834600097124795937944565816327352728003863637425270123464794001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12197954215069735072360662539593032041231578497469295963242203834600097124795937944565816327352728003863637425270123464794001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (12197954215069735072360662539593032041231578497469295963242203834600097124795937944565816327352728003863637425270123464794001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F01AtanP5 * (q11EdgeS004G006082F01AtanDown ^ 2)) = q11EdgeS004G006082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F01AtanDown ^ 2) 5 q11EdgeS004G006082F01AtanP5 q11EdgeS004G006082F01AtanP6 q11EdgeS004G006082F01AtanP5_exact hBridge19
def q11EdgeS004G006082F01AtanSeries : QI := ⟨((-183202672764095532414978537965334868545720640486662135722202299925293388575317011232112622008925184826818099451083214052689673471780177262168805730847789 : Rat) / (45045 * 2 ^ 494)), ((-183202672761998292006365455254263925357402451412775858015558313773147936751939770946611086930262589267157359841264088876099195978166600160160569909146579 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G006082F01AtanShifted : QI := ⟨((36354517053399809713987450399004354295279653837032449778821045692445838957484807344906021166081497828713407870064686381389298189021176026695560159768111121192623246691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((36354517053599818145729249892695536111621906867147696821072293449620403294590399085549818889661654462668232582409786898691325445754833180131725425851435456797789155997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G006082F01AtanPositive : QI := ⟨((308776835169267446154452744364656196990721068480072106480735681226759413746936360369186383286251908185131569631465463536336590023947233232542221371677650181479218777443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((308776835169467454587293131072792565291927259379062612712381035259999162658186098400817094056512817493760763003283181208645604812808732271355929247639674054675180319389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G006082F01AtanValue : QI := ⟨((772591643595 : Rat) / 549755813888), ((193147910899 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_a4e77d6aec91c16e : q11EdgeS004G006082F01AtanSeries.lo = N3.frac (-183202672764095532414978537965334868545720640486662135722202299925293388575317011232112622008925184826818099451083214052689673471780177262168805730847789) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f5cd5923d82148f : q11EdgeS004G006082F01AtanSeries.hi = N3.frac (-183202672761998292006365455254263925357402451412775858015558313773147936751939770946611086930262589267157359841264088876099195978166600160160569909146579) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanSeries_exact : atser q11EdgeS004G006082F01AtanRatio = q11EdgeS004G006082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082F01AtanRatio q11EdgeS004G006082F01AtanDown q11EdgeS004G006082F01AtanUp q11EdgeS004G006082F01AtanH0 q11EdgeS004G006082F01AtanP6 q11EdgeS004G006082F01AtanSeries
    q11EdgeS004G006082F01AtanDown_exact q11EdgeS004G006082F01AtanUp_exact q11EdgeS004G006082F01AtanH0_exact q11EdgeS004G006082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F01AtanDown = N3.frac (-21904024501) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G006082F01AtanUp = N3.frac (-87616098003) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G006082F01AtanH0 = N3.frac (8515004190011522063196906837844025384511595187830028754003411019547635626250947281191861377338930360446002246300128893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f68d3fa9865aad2a
  have hBridge7 : q11EdgeS004G006082F01AtanP6 = N3.frac (12197954215069735072360662539593032041231578497469295963242203834600097124795937944565816327352728003863637425270123464794001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_16ce940bb692c219
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-21904024501 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21904024500 rfl
  have hBridge11 : q11EdgeS004G006082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-21904024501 : Int) * (8515004190011522063196906837844025384511595187830028754003411019547635626250947281191861377338930360446002246300128893 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-186512860404130038744567117763549966038807926912822646851225216809744800694021228021685868091027536796341994490459059871730007393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanH0) = N3.frac (-186512860404130038744567117763549966038807926912822646851225216809744800694021228021685868091027536796341994490459059871730007393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G006082F01AtanDown) = N3.frac (21904024501) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21904024501) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21904024501 : Int) * (12197954215069735072360662539593032041231578497469295963242203834600097124795937944565816327352728003863637425270123464794001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (267184287988963700448566960175838656400014537623472225274077628190316678958509879363045220641399990665817936826097340916142808821818501 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G006082F01AtanDown) * q11EdgeS004G006082F01AtanP6) = N3.frac (267184287988963700448566960175838656400014537623472225274077628190316678958509879363045220641399990665817936826097340916142808821818501) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (267184287988963700448566960175838656400014537623472225274077628190316678958509879363045220641399990665817936826097340916142808821818501 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (267184287988963700448566960175838656400014537623472225274077628190316678958509879363045220641399990665817936826097340916142808821818501 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G006082F01AtanDown) * q11EdgeS004G006082F01AtanP6) / (13 : Rat)) = N3.frac (267184287988963700448566960175838656400014537623472225274077628190316678958509879363045220641399990665817936826097340916142808821818501) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-186512860404130038744567117763549966038807926912822646851225216809744800694021228021685868091027536796341994490459059871730007393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (267184287988963700448566960175838656400014537623472225274077628190316678958509879363045220641399990665817936826097340916142808821818501 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-183202672764095532414978537965334868545720640486662135722202299925293388575317011232112622008925184826818099451083214052689673471780177262168805730847789 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanH0) - (((-q11EdgeS004G006082F01AtanDown) * q11EdgeS004G006082F01AtanP6) / (13 : Rat))) = N3.frac (-183202672764095532414978537965334868545720640486662135722202299925293388575317011232112622008925184826818099451083214052689673471780177262168805730847789) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-186512860404130038744567117763549966038807926912822646851225216809744800694021228021685868091027536796341994490459059871730007393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (267184287988963700448566960175838656400014537623472225274077628190316678958509879363045220641399990665817936826097340916142808821818501 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-183202672764093680827862774446890759976686621924773283621456569262772239217353652337527439535461198923439054549147899934387468617207628392503670528635859 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanH0) + (((-q11EdgeS004G006082F01AtanDown) * q11EdgeS004G006082F01AtanP6) / (13 : Rat))) = N3.frac (-183202672764093680827862774446890759976686621924773283621456569262772239217353652337527439535461198923439054549147899934387468617207628392503670528635859) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-87616098003 : Int) * 274877906944 - (-21904024501 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G006082F01AtanUp - q11EdgeS004G006082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-183202672764093680827862774446890759976686621924773283621456569262772239217353652337527439535461198923439054549147899934387468617207628392503670528635859 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-183202672761998292006365455254263925357402451412775858015558313773147936751939770946611086930262589267157359841264088876099195978166600160160569909146579 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanH0) + (((-q11EdgeS004G006082F01AtanDown) * q11EdgeS004G006082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G006082F01AtanUp - q11EdgeS004G006082F01AtanDown)) = N3.frac (-183202672761998292006365455254263925357402451412775858015558313773147936751939770946611086930262589267157359841264088876099195978166600160160569909146579) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G006082F01AtanSeries.lo = N3.frac (-183202672764095532414978537965334868545720640486662135722202299925293388575317011232112622008925184826818099451083214052689673471780177262168805730847789) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a4e77d6aec91c16e
  have hBridge53 : q11EdgeS004G006082F01AtanSeries.hi = N3.frac (-183202672761998292006365455254263925357402451412775858015558313773147936751939770946611086930262589267157359841264088876099195978166600160160569909146579) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f5cd5923d82148f
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-183202672764095532414978537965334868545720640486662135722202299925293388575317011232112622008925184826818099451083214052689673471780177262168805730847789 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-183202672764095532414978537965334868545720640486662135722202299925293388575317011232112622008925184826818099451083214052689673471780177262168805730847789 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanH0) - (((-q11EdgeS004G006082F01AtanDown) * q11EdgeS004G006082F01AtanP6) / (13 : Rat))) = q11EdgeS004G006082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-183202672761998292006365455254263925357402451412775858015558313773147936751939770946611086930262589267157359841264088876099195978166600160160569909146579 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-183202672761998292006365455254263925357402451412775858015558313773147936751939770946611086930262589267157359841264088876099195978166600160160569909146579 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G006082F01AtanDown * q11EdgeS004G006082F01AtanH0) + (((-q11EdgeS004G006082F01AtanDown) * q11EdgeS004G006082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G006082F01AtanUp - q11EdgeS004G006082F01AtanDown)) = q11EdgeS004G006082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a475f42d3b4d0dbd : q11EdgeS004G006082F01AtanShifted.lo = N3.frac (36354517053399809713987450399004354295279653837032449778821045692445838957484807344906021166081497828713407870064686381389298189021176026695560159768111121192623246691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2086d1cd5704e62d : q11EdgeS004G006082F01AtanShifted.hi = N3.frac (36354517053599818145729249892695536111621906867147696821072293449620403294590399085549818889661654462668232582409786898691325445754833180131725425851435456797789155997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanShifted_exact : atanS q11EdgeS004G006082F01AtanReduced = q11EdgeS004G006082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082F01AtanReduced q11EdgeS004G006082F01AtanRatio q11EdgeS004G006082F01AtanIndex q11EdgeS004G006082F01AtanSeries q11EdgeS004G006082F01AtanShifted
    q11EdgeS004G006082F01AtanIndex_exact q11EdgeS004G006082F01AtanRatio_exact q11EdgeS004G006082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082F01AtanSeries.lo = N3.frac (-183202672764095532414978537965334868545720640486662135722202299925293388575317011232112622008925184826818099451083214052689673471780177262168805730847789) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a4e77d6aec91c16e
  have hBridge9 : q11EdgeS004G006082F01AtanSeries.hi = N3.frac (-183202672761998292006365455254263925357402451412775858015558313773147936751939770946611086930262589267157359841264088876099195978166600160160569909146579) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f5cd5923d82148f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-183202672764095532414978537965334868545720640486662135722202299925293388575317011232112622008925184826818099451083214052689673471780177262168805730847789 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (36354517053399809713987450399004354295279653837032449778821045692445838957484807344906021166081497828713407870064686381389298189021176026695560159768111121192623246691 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G006082F01AtanSeries.lo) = N3.frac (36354517053399809713987450399004354295279653837032449778821045692445838957484807344906021166081497828713407870064686381389298189021176026695560159768111121192623246691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-183202672761998292006365455254263925357402451412775858015558313773147936751939770946611086930262589267157359841264088876099195978166600160160569909146579 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (36354517053599818145729249892695536111621906867147696821072293449620403294590399085549818889661654462668232582409786898691325445754833180131725425851435456797789155997 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G006082F01AtanSeries.hi) = N3.frac (36354517053599818145729249892695536111621906867147696821072293449620403294590399085549818889661654462668232582409786898691325445754833180131725425851435456797789155997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082F01AtanShifted.lo = N3.frac (36354517053399809713987450399004354295279653837032449778821045692445838957484807344906021166081497828713407870064686381389298189021176026695560159768111121192623246691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a475f42d3b4d0dbd
  have hBridge21 : q11EdgeS004G006082F01AtanShifted.hi = N3.frac (36354517053599818145729249892695536111621906867147696821072293449620403294590399085549818889661654462668232582409786898691325445754833180131725425851435456797789155997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2086d1cd5704e62d
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (36354517053399809713987450399004354295279653837032449778821045692445838957484807344906021166081497828713407870064686381389298189021176026695560159768111121192623246691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (36354517053399809713987450399004354295279653837032449778821045692445838957484807344906021166081497828713407870064686381389298189021176026695560159768111121192623246691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G006082F01AtanSeries.lo) = q11EdgeS004G006082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (36354517053599818145729249892695536111621906867147696821072293449620403294590399085549818889661654462668232582409786898691325445754833180131725425851435456797789155997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (36354517053599818145729249892695536111621906867147696821072293449620403294590399085549818889661654462668232582409786898691325445754833180131725425851435456797789155997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G006082F01AtanSeries.hi) = q11EdgeS004G006082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c599f1f449bc4ddc : q11EdgeS004G006082F01AtanPositive.lo = N3.frac (308776835169267446154452744364656196990721068480072106480735681226759413746936360369186383286251908185131569631465463536336590023947233232542221371677650181479218777443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f237912bab557779 : q11EdgeS004G006082F01AtanPositive.hi = N3.frac (308776835169467454587293131072792565291927259379062612712381035259999162658186098400817094056512817493760763003283181208645604812808732271355929247639674054675180319389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F01AtanPositive_exact : atanP q11EdgeS004G006082F01AtanMagnitude = q11EdgeS004G006082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082F01AtanMagnitude q11EdgeS004G006082F01AtanReduced q11EdgeS004G006082F01AtanShifted q11EdgeS004G006082F01AtanPositive
    q11EdgeS004G006082F01AtanReduced_exact q11EdgeS004G006082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F01AtanMagnitude = N3.frac (5028168820822396111661) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (1 : Int) * 839638707675000000000 < (5028168820822396111661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4188530113147396111660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082F01AtanShifted.lo = N3.frac (36354517053399809713987450399004354295279653837032449778821045692445838957484807344906021166081497828713407870064686381389298189021176026695560159768111121192623246691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a475f42d3b4d0dbd
  have hBridge24 : q11EdgeS004G006082F01AtanShifted.hi = N3.frac (36354517053599818145729249892695536111621906867147696821072293449620403294590399085549818889661654462668232582409786898691325445754833180131725425851435456797789155997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2086d1cd5704e62d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (36354517053599818145729249892695536111621906867147696821072293449620403294590399085549818889661654462668232582409786898691325445754833180131725425851435456797789155997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (308776835169267446154452744364656196990721068480072106480735681226759413746936360369186383286251908185131569631465463536336590023947233232542221371677650181479218777443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082F01AtanShifted.hi) = N3.frac (308776835169267446154452744364656196990721068480072106480735681226759413746936360369186383286251908185131569631465463536336590023947233232542221371677650181479218777443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (36354517053399809713987450399004354295279653837032449778821045692445838957484807344906021166081497828713407870064686381389298189021176026695560159768111121192623246691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (308776835169467454587293131072792565291927259379062612712381035259999162658186098400817094056512817493760763003283181208645604812808732271355929247639674054675180319389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082F01AtanShifted.lo) = N3.frac (308776835169467454587293131072792565291927259379062612712381035259999162658186098400817094056512817493760763003283181208645604812808732271355929247639674054675180319389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082F01AtanPositive.lo = N3.frac (308776835169267446154452744364656196990721068480072106480735681226759413746936360369186383286251908185131569631465463536336590023947233232542221371677650181479218777443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c599f1f449bc4ddc
  have hBridge46 : q11EdgeS004G006082F01AtanPositive.hi = N3.frac (308776835169467454587293131072792565291927259379062612712381035259999162658186098400817094056512817493760763003283181208645604812808732271355929247639674054675180319389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f237912bab557779
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (308776835169267446154452744364656196990721068480072106480735681226759413746936360369186383286251908185131569631465463536336590023947233232542221371677650181479218777443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (308776835169267446154452744364656196990721068480072106480735681226759413746936360369186383286251908185131569631465463536336590023947233232542221371677650181479218777443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082F01AtanShifted.hi) = q11EdgeS004G006082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (308776835169467454587293131072792565291927259379062612712381035259999162658186098400817094056512817493760763003283181208645604812808732271355929247639674054675180319389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (308776835169467454587293131072792565291927259379062612712381035259999162658186098400817094056512817493760763003283181208645604812808732271355929247639674054675180319389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082F01AtanShifted.lo) = q11EdgeS004G006082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082F01AtanValue_exact : atanI q11EdgeS004G006082F01AtanArgument = q11EdgeS004G006082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082F01AtanArgument q11EdgeS004G006082F01AtanMagnitude q11EdgeS004G006082F01AtanPositive q11EdgeS004G006082F01AtanValue
    q11EdgeS004G006082F01AtanMagnitude_exact q11EdgeS004G006082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F01AtanArgument = N3.frac (5028168820822396111661) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (0 : Int) * 839638707675000000000 ≤ (5028168820822396111661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028168820822396111661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082F01AtanPositive.lo = N3.frac (308776835169267446154452744364656196990721068480072106480735681226759413746936360369186383286251908185131569631465463536336590023947233232542221371677650181479218777443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c599f1f449bc4ddc
  have hBridge10 : q11EdgeS004G006082F01AtanPositive.hi = N3.frac (308776835169467454587293131072792565291927259379062612712381035259999162658186098400817094056512817493760763003283181208645604812808732271355929247639674054675180319389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f237912bab557779
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1545183287190 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (308776835169267446154452744364656196990721068480072106480735681226759413746936360369186383286251908185131569631465463536336590023947233232542221371677650181479218777443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 219153259844629243534309609625450759979744216460438290957573430252801651259930983438614257403557623689588287516120593727241500868306408986057078676917645503177601056768 rfl
  have hInt13 : (308776835169267446154452744364656196990721068480072106480735681226759413746936360369186383286251908185131569631465463536336590023947233232542221371677650181479218777443 : Int) * 1099511627776 < ((1545183287190 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 564183044408053438477964149601077899077038752598623871255827944580958076219551496259474490965807311809218909447783348267021107433498532102047851082354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G006082F01AtanPositive.lo) = N3.frac (1545183287190) 1099511627776 := root129_rdn_cert (1545183287190 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1545183287192 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (308776835169467454587293131072792565291927259379062612712381035259999162658186098400817094056512817493760763003283181208645604812808732271355929247639674054675180319389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 219347414516852311217854570094665741658571263174056311963987308329142263535637423225167691661829360129359542928238827631696740874085852189054322925981535917718963748863 rfl
  have hInt17 : (308776835169467454587293131072792565291927259379062612712381035259999162658186098400817094056512817493760763003283181208645604812808732271355929247639674054675180319389 : Int) * 1099511627776 ≤ (1545183287192 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 370028372184985754933003680386096220249992038980602864841949868240345800513111709706040232694070872037963497329549443811781101654055329104803602018464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G006082F01AtanPositive.hi) = N3.frac (1545183287192) 1099511627776 := root129_rup_cert (1545183287192 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082F01AtanValue.lo = N3.frac (772591643595) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G006082F01AtanValue.hi = N3.frac (193147910899) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1545183287190 : Int) * 549755813888 = (772591643595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082F01AtanPositive.lo) = q11EdgeS004G006082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1545183287192 : Int) * 137438953472 = (193147910899 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082F01AtanPositive.hi) = q11EdgeS004G006082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082F01 : EV := ⟨⟨((2271604182559 : Rat) / 1099511627776), ((2271604182565 : Rat) / 1099511627776)⟩, ⟨((2909586871359 : Rat) / 2199023255552), ((2909586871361 : Rat) / 2199023255552)⟩, ⟨((772591643595 : Rat) / 549755813888), ((193147910899 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G006082F01AtU_exact : edge q11EdgeS004G006082F01U q11EdgeS004G006082Y = q11EdgeS004G006082F01 := by
  refine q11Edge082_exact q11EdgeS004G006082F01U q11EdgeS004G006082Y q11EdgeS004G006082F01LogArgument q11EdgeS004G006082F01AtanArgument q11EdgeS004G006082F01LogValue q11EdgeS004G006082F01AtanValue q11EdgeS004G006082F01
    q11EdgeS004G006082F01LogArgument_exact q11EdgeS004G006082F01AtanArgument_exact q11EdgeS004G006082F01LogValue_exact q11EdgeS004G006082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F01U = N3.frac (5028168820822396111661) (1357548392963695445000) := rfl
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
  have hInt18 : (0 : Int) * 1357548392963695445000 ≤ (5028168820822396111661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028168820822396111661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082F01LogValue.lo = N3.frac (2909586871359) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G006082F01LogValue.hi = N3.frac (2909586871361) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2909586871359 : Int) * (2199023255552 : Int) = (2909586871359 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.lo) = N3.frac (2909586871359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2909586871361 : Int) * (2199023255552 : Int) = (2909586871361 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.hi) = N3.frac (2909586871361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082F01AtanValue.lo = N3.frac (772591643595) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G006082F01AtanValue.hi = N3.frac (193147910899) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2909586871359 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (710563615807 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.lo) - (1 : Rat)) = N3.frac (710563615807) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5028168820822396111661 : Int) * (710563615807 : Int) * (2985280486664411367208533360640000 : Int) = (3572833818211581292467457476625427 : Int) * 1357548392963695445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.lo) - (1 : Rat))) = N3.frac (3572833818211581292467457476625427) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (772591643595 : Int) * (2332250380206571380631666688 : Int) = (2027180778714406222161328125 : Int) * 271509678592739089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082F01AtanValue.lo) = N3.frac (2027180778714406222161328125) (2332250380206571380631666688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3572833818211581292467457476625427 : Int) * 2332250380206571380631666688 + (2027180778714406222161328125 : Int) * 2985280486664411367208533360640000) * (2985280486664411367208533360640000 : Int) = (6167625214966021256833957476625427 : Int) * 2985280486664411367208533360640000 * 2332250380206571380631666688 := rfl
  have hBridge57 : ((q11EdgeS004G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F01AtanValue.lo)) = N3.frac (6167625214966021256833957476625427) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2909586871361 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (710563615809 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.hi) - (1 : Rat)) = N3.frac (710563615809) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5028168820822396111661 : Int) * (710563615809 : Int) * (2985280486664411367208533360640000 : Int) = (3572833818221637630109102268848749 : Int) * 1357548392963695445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.hi) - (1 : Rat))) = N3.frac (3572833818221637630109102268848749) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (583062595051642845157916672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (193147910899 : Int) * (583062595051642845157916672 : Int) = (506795194679257523280703125 : Int) * 271509678592739089 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082F01AtanValue.hi) = N3.frac (506795194679257523280703125) (583062595051642845157916672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (583062595051642845157916672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3572833818221637630109102268848749 : Int) * 583062595051642845157916672 + (506795194679257523280703125 : Int) * 2985280486664411367208533360640000) * (2985280486664411367208533360640000 : Int) = (6167625214979436149306302268848749 : Int) * 2985280486664411367208533360640000 * 583062595051642845157916672 := rfl
  have hBridge77 : ((q11EdgeS004G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F01AtanValue.hi)) = N3.frac (6167625214979436149306302268848749) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2985280486664411367208533360640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2271604182559 : Int) * 2985280486664411367208533360640000 ≤ (6167625214966021256833957476625427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 948064267073946890480367123300352 rfl
  have hInt80 : (6167625214966021256833957476625427 : Int) * 1099511627776 < ((2271604182559 : Int)+1) * 2985280486664411367208533360640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2037216219590464476728166237339647 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F01AtanValue.lo))) = N3.frac (2271604182559) 1099511627776 := root129_rdn_cert (2271604182559 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2985280486664411367208533360640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2271604182565 : Int)-1) * 2985280486664411367208533360640000 < (6167625214979436149306302268848749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771492092459721615418978650292223 rfl
  have hInt84 : (6167625214979436149306302268848749 : Int) * 1099511627776 ≤ (2271604182565 : Int) * 2985280486664411367208533360640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2213788394204689751789554710347776 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F01AtanValue.hi))) = N3.frac (2271604182565) 1099511627776 := root129_rup_cert (2271604182565 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082F01.g.lo = N3.frac (2271604182559) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2271604182559 : Int) * 1099511627776 = (2271604182559 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F01AtanValue.lo))) = q11EdgeS004G006082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082F01.g.hi = N3.frac (2271604182565) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2271604182565 : Int) * 1099511627776 = (2271604182565 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F01AtanValue.hi))) = q11EdgeS004G006082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082F01.l.lo = N3.frac (2909586871359) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2909586871359 : Int) * 2199023255552 = (2909586871359 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.lo) = q11EdgeS004G006082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082F01.l.hi = N3.frac (2909586871361) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2909586871361 : Int) * 2199023255552 = (2909586871361 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F01LogValue.hi) = q11EdgeS004G006082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082F01.a.lo = N3.frac (772591643595) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (772591643595 : Int) * 549755813888 = (772591643595 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G006082F01AtanValue.lo = q11EdgeS004G006082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082F01.a.hi = N3.frac (193147910899) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (193147910899 : Int) * 137438953472 = (193147910899 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G006082F01AtanValue.hi = q11EdgeS004G006082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082F01_exact : edge (q11EdgeS004G006082X + frequencyEdge 1) q11EdgeS004G006082Y = q11EdgeS004G006082F01 := by
  rw [q11EdgeS004G006082F01U_exact]
  exact q11EdgeS004G006082F01AtU_exact

end Li2Lean.P0.Q11Data
end
