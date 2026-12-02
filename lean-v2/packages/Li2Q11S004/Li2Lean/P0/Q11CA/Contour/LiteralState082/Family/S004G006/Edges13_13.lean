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
def q11EdgeS004G006082F04U : Rat := ((9100813999713482446661 : Rat) / 1357548392963695445000)
def q11EdgeS004G006082F04LogArgument : Rat := ((83529808616807058182641081416371366710048921 : Rat) / 1842937639238312068403657790713748025000000)
def q11EdgeS004G006082F04AtanArgument : Rat := ((9100813999713482446661 : Rat) / 839638707675000000000)
theorem q11EdgeS004G006082F04U_exact : q11EdgeS004G006082X + frequencyEdge 4 = q11EdgeS004G006082F04U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 2 + (9 : Int) * 1357548392963695445000) * (1357548392963695445000 : Int) = (9100813999713482446661 : Int) * 1357548392963695445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G006082X + frequencyEdge 4) = N3.frac (9100813999713482446661) (1357548392963695445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082F04U = N3.frac (9100813999713482446661) (1357548392963695445000) := rfl
  have hInt9 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9100813999713482446661 : Int) * 1357548392963695445000 = (9100813999713482446661 : Int) * 1357548392963695445000 := rfl
  have hBridge12 : (q11EdgeS004G006082X + frequencyEdge 4) = q11EdgeS004G006082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082F04LogArgument_exact : q11EdgeS004G006082F04U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082F04LogArgument := by
  have hBridge1 : q11EdgeS004G006082F04U = N3.frac (9100813999713482446661) (1357548392963695445000) := rfl
  have hInt2 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9100813999713482446661 : Int) * (9100813999713482446661 : Int) * (1842937639238312068403657790713748025000000 : Int) = (82824815457380914078735456416371366710048921 : Int) * 1357548392963695445000 * 1357548392963695445000 := rfl
  have hBridge6 : (q11EdgeS004G006082F04U * q11EdgeS004G006082F04U) = N3.frac (82824815457380914078735456416371366710048921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04U ^ 2) = (q11EdgeS004G006082F04U * q11EdgeS004G006082F04U) := pow_two q11EdgeS004G006082F04U
  have hBridge8 : (q11EdgeS004G006082F04U ^ 2) = N3.frac (82824815457380914078735456416371366710048921) (1842937639238312068403657790713748025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((82824815457380914078735456416371366710048921 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 1842937639238312068403657790713748025000000) * (1842937639238312068403657790713748025000000 : Int) = (83529808616807058182641081416371366710048921 : Int) * 1842937639238312068403657790713748025000000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082F04U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (83529808616807058182641081416371366710048921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082F04LogArgument = N3.frac (83529808616807058182641081416371366710048921) (1842937639238312068403657790713748025000000) := rfl
  have hInt23 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83529808616807058182641081416371366710048921 : Int) * 1842937639238312068403657790713748025000000 = (83529808616807058182641081416371366710048921 : Int) * 1842937639238312068403657790713748025000000 := rfl
  have hBridge26 : ((q11EdgeS004G006082F04U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082F04AtanArgument_exact : q11EdgeS004G006082F04U / q11EdgeS004G006082Y = q11EdgeS004G006082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G006082F04U = N3.frac (9100813999713482446661) (1357548392963695445000) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9100813999713482446661 : Int) * 271509678592739089 * (839638707675000000000 : Int) = (9100813999713482446661 : Int) * 1357548392963695445000 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082F04U / q11EdgeS004G006082Y) = N3.frac (9100813999713482446661) (839638707675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082F04AtanArgument = N3.frac (9100813999713482446661) (839638707675000000000) := rfl
  have hInt10 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9100813999713482446661 : Int) * 839638707675000000000 = (9100813999713482446661 : Int) * 839638707675000000000 := rfl
  have hBridge13 : (q11EdgeS004G006082F04U / q11EdgeS004G006082Y) = q11EdgeS004G006082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082F04LogK : Int := 6
def q11EdgeS004G006082F04LogDown : Rat := ((12166641881 : Rat) / 17179869184)
def q11EdgeS004G006082F04LogUp : Rat := ((778665080385 : Rat) / 1099511627776)
def q11EdgeS004G006082F04LogY : Rat := ((-5013227303 : Rat) / 29346511065)
theorem q11EdgeS004G006082F04LogK_exact : logRed q11EdgeS004G006082F04LogArgument = q11EdgeS004G006082F04LogK := by
  have hBridge1 : q11EdgeS004G006082F04LogArgument = N3.frac (83529808616807058182641081416371366710048921) (1842937639238312068403657790713748025000000) := rfl
  have hInt2 : (1842937639238312068403657790713748025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (71172238272769735979092845623117487589481 : Int) * 83529808616807058182641081416371366710048921 + (-3225829954946995566225720564454625750334715 : Int) * 1842937639238312068403657790713748025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082F04LogArgument.num = (83529808616807058182641081416371366710048921 : Int) ∧ q11EdgeS004G006082F04LogArgument.den = (1842937639238312068403657790713748025000000 : Nat) := N3.canonical hInt2 (71172238272769735979092845623117487589481) (-3225829954946995566225720564454625750334715) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 83529808616807058182641081416371366710048921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (83529808616807058182641081416371366710048921 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 83529808616807058182641081416371366710048921 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1842937639238312068403657790713748025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1842937639238312068403657790713748025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1842937639238312068403657790713748025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58974004455625986188917049302839936800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83529808616807058182641081416371366710048921 : Int) * 1 * (58974004455625986188917049302839936800000000 : Int) = (83529808616807058182641081416371366710048921 : Int) * 1842937639238312068403657790713748025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082F04LogArgument / pow2z (5 : Int)) = N3.frac (83529808616807058182641081416371366710048921) (58974004455625986188917049302839936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (58974004455625986188917049302839936800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58974004455625986188917049302839936799999999 rfl
  have hInt41 : (4 : Int) * 58974004455625986188917049302839936800000000 < (83529808616807058182641081416371366710048921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14693408027917229792255047037754352930146762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G006082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G006082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 83529808616807058182641081416371366710048921 : Int) - (Nat.log2 1842937639238312068403657790713748025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G006082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G006082F04LogDown_exact : rdn (q11EdgeS004G006082F04LogArgument / pow2z q11EdgeS004G006082F04LogK) = q11EdgeS004G006082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G006082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G006082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F04LogArgument = N3.frac (83529808616807058182641081416371366710048921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (117948008911251972377834098605679873600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83529808616807058182641081416371366710048921 : Int) * 1 * (117948008911251972377834098605679873600000000 : Int) = (83529808616807058182641081416371366710048921 : Int) * 1842937639238312068403657790713748025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F04LogArgument / pow2z q11EdgeS004G006082F04LogK) = N3.frac (83529808616807058182641081416371366710048921) (117948008911251972377834098605679873600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (117948008911251972377834098605679873600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (778665080384 : Int) * 117948008911251972377834098605679873600000000 ≤ (83529808616807058182641081416371366710048921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70514180456899724275523930968747482902429696 rfl
  have hInt18 : (83529808616807058182641081416371366710048921 : Int) * 1099511627776 < ((778665080384 : Int)+1) * 117948008911251972377834098605679873600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47433828454352248102310167636932390697570303 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082F04LogArgument / pow2z q11EdgeS004G006082F04LogK)) = N3.frac (778665080384) 1099511627776 := root129_rdn_cert (778665080384 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082F04LogDown = N3.frac (12166641881) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (778665080384 : Int) * 17179869184 = (12166641881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082F04LogArgument / pow2z q11EdgeS004G006082F04LogK)) = q11EdgeS004G006082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082F04LogUp_exact : rup (q11EdgeS004G006082F04LogArgument / pow2z q11EdgeS004G006082F04LogK) = q11EdgeS004G006082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G006082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G006082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F04LogArgument = N3.frac (83529808616807058182641081416371366710048921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (117948008911251972377834098605679873600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83529808616807058182641081416371366710048921 : Int) * 1 * (117948008911251972377834098605679873600000000 : Int) = (83529808616807058182641081416371366710048921 : Int) * 1842937639238312068403657790713748025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F04LogArgument / pow2z q11EdgeS004G006082F04LogK) = N3.frac (83529808616807058182641081416371366710048921) (117948008911251972377834098605679873600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (117948008911251972377834098605679873600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((778665080385 : Int)-1) * 117948008911251972377834098605679873600000000 < (83529808616807058182641081416371366710048921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70514180456899724275523930968747482902429695 rfl
  have hInt18 : (83529808616807058182641081416371366710048921 : Int) * 1099511627776 ≤ (778665080385 : Int) * 117948008911251972377834098605679873600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47433828454352248102310167636932390697570304 rfl
  have hBridge19 : (rup (q11EdgeS004G006082F04LogArgument / pow2z q11EdgeS004G006082F04LogK)) = N3.frac (778665080385) 1099511627776 := root129_rup_cert (778665080385 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082F04LogUp = N3.frac (778665080385) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (778665080385 : Int) * 1099511627776 = (778665080385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082F04LogArgument / pow2z q11EdgeS004G006082F04LogK)) = q11EdgeS004G006082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082F04LogY_exact : logCoordinate q11EdgeS004G006082F04LogDown = q11EdgeS004G006082F04LogY := by
  have hBridge1 : q11EdgeS004G006082F04LogDown = N3.frac (12166641881) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12166641881 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-5013227303 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082F04LogDown - (1 : Rat)) = N3.frac (-5013227303) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((12166641881 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (29346511065 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082F04LogDown + (1 : Rat)) = N3.frac (29346511065) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-5013227303 : Int) * 17179869184 * (29346511065 : Int) = (-5013227303 : Int) * 17179869184 * (29346511065 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082F04LogDown - (1 : Rat)) / (q11EdgeS004G006082F04LogDown + (1 : Rat))) = N3.frac (-5013227303) (29346511065) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082F04LogDown = ((q11EdgeS004G006082F04LogDown - (1 : Rat)) / (q11EdgeS004G006082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082F04LogDown = N3.frac (-5013227303) (29346511065) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt23 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-5013227303 : Int) * 29346511065 = (-5013227303 : Int) * 29346511065 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082F04LogDown = q11EdgeS004G006082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082F04LogH0 : Rat := ((584781913685286366980367871811852522899420441381166467531813655336569237738035603977393038160079423712036 : Rat) / 579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875)
def q11EdgeS004G006082F04LogH1 : Rat := ((228127985466683936952008039043559010312319831119611527236049943432796300477333393329 : Rat) / 672360183837920044480682690451249988281228372865589854504977123065895014549007421875)
def q11EdgeS004G006082F04LogH2 : Rat := ((159472097136166251991776032068069553802142655802792955416506656 : Rat) / 780708727552703247371644373027391218009692978460543789650171875)
def q11EdgeS004G006082F04LogH3 : Rat := ((927584188664083302135262922471987962324063 : Rat) / 6345620879250674272957428247976901889333125)
def q11EdgeS004G006082F04LogH4 : Rat := ((119747985932021526676 : Rat) / 1052599425396649086275)
def q11EdgeS004G006082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082F04LogP1 : Rat := ((25132447991544653809 : Rat) / 861217711688167434225)
def q11EdgeS004G006082F04LogP2 : Rat := ((631639942047696903136881743209658208481 : Rat) / 741695946925403486449569535477819701350625)
def q11EdgeS004G006082F04LogP3 : Rat := ((15874657992896021559772262543105159023356667840508292754129 : Rat) / 638761686179484475122254487022410996553385164194990373350140625)
def q11EdgeS004G006082F04LogP4 : Rat := ((398969016390017902264194199252463888764946060294258879752229889149462460327361 : Rat) / 550112877685570945484194928551022717684641395980937153685890373417550466449187890625)
def q11EdgeS004G006082F04LogP5 : Rat := ((10027068054659851494663588534282822857929175493916591628681652415013685495153203666101559555568049 : Rat) / 473766953690560154969014756902586105904080583531273497293641468454591739801734742053770436401346181640625)
def q11EdgeS004G006082F04LogP6 : Rat := ((252004766391417543694488961195229832630376851615213867284818741175129973896420226307391218669598044546620044046548641 : Rat) / 408016491730858207912047341312911925740930654475492917380551872996449936345015261879962221800223844076602231265004707275390625)
theorem q11EdgeS004G006082F04LogH6_exact : hsum (q11EdgeS004G006082F04LogY ^ 2) 6 0 = q11EdgeS004G006082F04LogH6 := by
  have hBridge1 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt2 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge6 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge8 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082F04LogH5_exact : hsum (q11EdgeS004G006082F04LogY ^ 2) 5 1 = q11EdgeS004G006082F04LogH5 := by
  have hBridge1 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt2 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge6 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge8 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25132447991544653809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 861217711688167434225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH6)) = q11EdgeS004G006082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F04LogY ^ 2) 5 0 q11EdgeS004G006082F04LogH6 q11EdgeS004G006082F04LogH5 q11EdgeS004G006082F04LogH6_exact hBridge32
theorem q11EdgeS004G006082F04LogH4_exact : hsum (q11EdgeS004G006082F04LogY ^ 2) 4 2 = q11EdgeS004G006082F04LogH4 := by
  have hBridge1 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt2 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge6 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge8 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F04LogH4 = N3.frac (119747985932021526676) (1052599425396649086275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9473394828569841776475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25132447991544653809 : Int) * (1 : Int) * (9473394828569841776475 : Int) = (25132447991544653809 : Int) * 861217711688167434225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH5) = N3.frac (25132447991544653809) (9473394828569841776475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9473394828569841776475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1052599425396649086275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9473394828569841776475 + (25132447991544653809 : Int) * 9) * (1052599425396649086275 : Int) = (119747985932021526676 : Int) * 9 * 9473394828569841776475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH5)) = N3.frac (119747985932021526676) (1052599425396649086275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1052599425396649086275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1052599425396649086275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119747985932021526676 : Int) * 1052599425396649086275 = (119747985932021526676 : Int) * 1052599425396649086275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH5)) = q11EdgeS004G006082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F04LogY ^ 2) 4 1 q11EdgeS004G006082F04LogH5 q11EdgeS004G006082F04LogH4 q11EdgeS004G006082F04LogH5_exact hBridge32
theorem q11EdgeS004G006082F04LogH3_exact : hsum (q11EdgeS004G006082F04LogY ^ 2) 3 3 = q11EdgeS004G006082F04LogH3 := by
  have hBridge1 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt2 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge6 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge8 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F04LogH3 = N3.frac (927584188664083302135262922471987962324063) (6345620879250674272957428247976901889333125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F04LogH4 = N3.frac (119747985932021526676) (1052599425396649086275) := rfl
  have hInt19 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1052599425396649086275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (906517268464382038993918321139557412761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25132447991544653809 : Int) * (119747985932021526676 : Int) * (906517268464382038993918321139557412761875 : Int) = (3009560028528751877334943047490078508884 : Int) * 861217711688167434225 * 1052599425396649086275 := rfl
  have hBridge23 : ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH4) = N3.frac (3009560028528751877334943047490078508884) (906517268464382038993918321139557412761875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (906517268464382038993918321139557412761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6345620879250674272957428247976901889333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 906517268464382038993918321139557412761875 + (3009560028528751877334943047490078508884 : Int) * 7) * (6345620879250674272957428247976901889333125 : Int) = (927584188664083302135262922471987962324063 : Int) * 7 * 906517268464382038993918321139557412761875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH4)) = N3.frac (927584188664083302135262922471987962324063) (6345620879250674272957428247976901889333125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6345620879250674272957428247976901889333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6345620879250674272957428247976901889333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (927584188664083302135262922471987962324063 : Int) * 6345620879250674272957428247976901889333125 = (927584188664083302135262922471987962324063 : Int) * 6345620879250674272957428247976901889333125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH4)) = q11EdgeS004G006082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F04LogY ^ 2) 3 2 q11EdgeS004G006082F04LogH4 q11EdgeS004G006082F04LogH3 q11EdgeS004G006082F04LogH4_exact hBridge32
theorem q11EdgeS004G006082F04LogH2_exact : hsum (q11EdgeS004G006082F04LogY ^ 2) 2 4 = q11EdgeS004G006082F04LogH2 := by
  have hBridge1 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt2 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge6 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge8 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F04LogH2 = N3.frac (159472097136166251991776032068069553802142655802792955416506656) (780708727552703247371644373027391218009692978460543789650171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F04LogH3 = N3.frac (927584188664083302135262922471987962324063) (6345620879250674272957428247976901889333125) := rfl
  have hInt19 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6345620879250674272957428247976901889333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (780708727552703247371644373027391218009692978460543789650171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25132447991544653809 : Int) * (927584188664083302135262922471987962324063 : Int) * (780708727552703247371644373027391218009692978460543789650171875 : Int) = (3330351625625602517447157462591310200204060110684197486472281 : Int) * 861217711688167434225 * 6345620879250674272957428247976901889333125 := rfl
  have hBridge23 : ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH3) = N3.frac (3330351625625602517447157462591310200204060110684197486472281) (780708727552703247371644373027391218009692978460543789650171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (780708727552703247371644373027391218009692978460543789650171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (780708727552703247371644373027391218009692978460543789650171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 780708727552703247371644373027391218009692978460543789650171875 + (3330351625625602517447157462591310200204060110684197486472281 : Int) * 5) * (780708727552703247371644373027391218009692978460543789650171875 : Int) = (159472097136166251991776032068069553802142655802792955416506656 : Int) * 5 * 780708727552703247371644373027391218009692978460543789650171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH3)) = N3.frac (159472097136166251991776032068069553802142655802792955416506656) (780708727552703247371644373027391218009692978460543789650171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (780708727552703247371644373027391218009692978460543789650171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (780708727552703247371644373027391218009692978460543789650171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159472097136166251991776032068069553802142655802792955416506656 : Int) * 780708727552703247371644373027391218009692978460543789650171875 = (159472097136166251991776032068069553802142655802792955416506656 : Int) * 780708727552703247371644373027391218009692978460543789650171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH3)) = q11EdgeS004G006082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F04LogY ^ 2) 2 3 q11EdgeS004G006082F04LogH3 q11EdgeS004G006082F04LogH2 q11EdgeS004G006082F04LogH3_exact hBridge32
theorem q11EdgeS004G006082F04LogH1_exact : hsum (q11EdgeS004G006082F04LogY ^ 2) 1 5 = q11EdgeS004G006082F04LogH1 := by
  have hBridge1 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt2 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge6 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge8 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F04LogH1 = N3.frac (228127985466683936952008039043559010312319831119611527236049943432796300477333393329) (672360183837920044480682690451249988281228372865589854504977123065895014549007421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F04LogH2 = N3.frac (159472097136166251991776032068069553802142655802792955416506656) (780708727552703247371644373027391218009692978460543789650171875) := rfl
  have hInt19 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (780708727552703247371644373027391218009692978460543789650171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (672360183837920044480682690451249988281228372865589854504977123065895014549007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25132447991544653809 : Int) * (159472097136166251991776032068069553802142655802792955416506656 : Int) * (672360183837920044480682690451249988281228372865589854504977123065895014549007421875 : Int) = (4007924187377255458447142226475680885243706831081575734390902410831295627664252704 : Int) * 861217711688167434225 * 780708727552703247371644373027391218009692978460543789650171875 := rfl
  have hBridge23 : ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH2) = N3.frac (4007924187377255458447142226475680885243706831081575734390902410831295627664252704) (672360183837920044480682690451249988281228372865589854504977123065895014549007421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (672360183837920044480682690451249988281228372865589854504977123065895014549007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (672360183837920044480682690451249988281228372865589854504977123065895014549007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 672360183837920044480682690451249988281228372865589854504977123065895014549007421875 + (4007924187377255458447142226475680885243706831081575734390902410831295627664252704 : Int) * 3) * (672360183837920044480682690451249988281228372865589854504977123065895014549007421875 : Int) = (228127985466683936952008039043559010312319831119611527236049943432796300477333393329 : Int) * 3 * 672360183837920044480682690451249988281228372865589854504977123065895014549007421875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH2)) = N3.frac (228127985466683936952008039043559010312319831119611527236049943432796300477333393329) (672360183837920044480682690451249988281228372865589854504977123065895014549007421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (672360183837920044480682690451249988281228372865589854504977123065895014549007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (672360183837920044480682690451249988281228372865589854504977123065895014549007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228127985466683936952008039043559010312319831119611527236049943432796300477333393329 : Int) * 672360183837920044480682690451249988281228372865589854504977123065895014549007421875 = (228127985466683936952008039043559010312319831119611527236049943432796300477333393329 : Int) * 672360183837920044480682690451249988281228372865589854504977123065895014549007421875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH2)) = q11EdgeS004G006082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F04LogY ^ 2) 1 4 q11EdgeS004G006082F04LogH2 q11EdgeS004G006082F04LogH1 q11EdgeS004G006082F04LogH2_exact hBridge32
theorem q11EdgeS004G006082F04LogH0_exact : hsum (q11EdgeS004G006082F04LogY ^ 2) 0 6 = q11EdgeS004G006082F04LogH0 := by
  have hBridge1 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt2 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge6 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge8 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F04LogH0 = N3.frac (584781913685286366980367871811852522899420441381166467531813655336569237738035603977393038160079423712036) (579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F04LogH1 = N3.frac (228127985466683936952008039043559010312319831119611527236049943432796300477333393329) (672360183837920044480682690451249988281228372865589854504977123065895014549007421875) := rfl
  have hInt19 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (672360183837920044480682690451249988281228372865589854504977123065895014549007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25132447991544653809 : Int) * (228127985466683936952008039043559010312319831119611527236049943432796300477333393329 : Int) * (579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875 : Int) = (5733414730157288684905391153136171238877505954054415284029638336512666869248697022784727002878535040161 : Int) * 861217711688167434225 * 672360183837920044480682690451249988281228372865589854504977123065895014549007421875 := rfl
  have hBridge23 : ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH1) = N3.frac (5733414730157288684905391153136171238877505954054415284029638336512666869248697022784727002878535040161) (579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875 + (5733414730157288684905391153136171238877505954054415284029638336512666869248697022784727002878535040161 : Int) * 1) * (579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875 : Int) = (584781913685286366980367871811852522899420441381166467531813655336569237738035603977393038160079423712036 : Int) * 1 * 579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH1)) = N3.frac (584781913685286366980367871811852522899420441381166467531813655336569237738035603977393038160079423712036) (579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (584781913685286366980367871811852522899420441381166467531813655336569237738035603977393038160079423712036 : Int) * 579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875 = (584781913685286366980367871811852522899420441381166467531813655336569237738035603977393038160079423712036 : Int) * 579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082F04LogY ^ 2) * q11EdgeS004G006082F04LogH1)) = q11EdgeS004G006082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F04LogY ^ 2) 0 5 q11EdgeS004G006082F04LogH1 q11EdgeS004G006082F04LogH0 q11EdgeS004G006082F04LogH1_exact hBridge32
theorem q11EdgeS004G006082F04LogP0_exact : (q11EdgeS004G006082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082F04LogP0 := by
  have hBridge1 : q11EdgeS004G006082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082F04LogP1_exact : (q11EdgeS004G006082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082F04LogP1 := by
  have hBridge1 : q11EdgeS004G006082F04LogP1 = N3.frac (25132447991544653809) (861217711688167434225) := rfl
  have hBridge2 : q11EdgeS004G006082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt4 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge8 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge10 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (25132447991544653809 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 1 * 861217711688167434225 := rfl
  have hBridge15 : (q11EdgeS004G006082F04LogP0 * (q11EdgeS004G006082F04LogY ^ 2)) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25132447991544653809 : Int) * 861217711688167434225 = (25132447991544653809 : Int) * 861217711688167434225 := rfl
  have hBridge19 : (q11EdgeS004G006082F04LogP0 * (q11EdgeS004G006082F04LogY ^ 2)) = q11EdgeS004G006082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F04LogY ^ 2) 0 q11EdgeS004G006082F04LogP0 q11EdgeS004G006082F04LogP1 q11EdgeS004G006082F04LogP0_exact hBridge19
theorem q11EdgeS004G006082F04LogP2_exact : (q11EdgeS004G006082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082F04LogP2 := by
  have hBridge1 : q11EdgeS004G006082F04LogP2 = N3.frac (631639942047696903136881743209658208481) (741695946925403486449569535477819701350625) := rfl
  have hBridge2 : q11EdgeS004G006082F04LogP1 = N3.frac (25132447991544653809) (861217711688167434225) := rfl
  have hBridge3 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt4 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge8 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge10 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge9.trans hBridge8
  have hInt11 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (741695946925403486449569535477819701350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25132447991544653809 : Int) * (25132447991544653809 : Int) * (741695946925403486449569535477819701350625 : Int) = (631639942047696903136881743209658208481 : Int) * 861217711688167434225 * 861217711688167434225 := rfl
  have hBridge15 : (q11EdgeS004G006082F04LogP1 * (q11EdgeS004G006082F04LogY ^ 2)) = N3.frac (631639942047696903136881743209658208481) (741695946925403486449569535477819701350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (741695946925403486449569535477819701350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (741695946925403486449569535477819701350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (631639942047696903136881743209658208481 : Int) * 741695946925403486449569535477819701350625 = (631639942047696903136881743209658208481 : Int) * 741695946925403486449569535477819701350625 := rfl
  have hBridge19 : (q11EdgeS004G006082F04LogP1 * (q11EdgeS004G006082F04LogY ^ 2)) = q11EdgeS004G006082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F04LogY ^ 2) 1 q11EdgeS004G006082F04LogP1 q11EdgeS004G006082F04LogP2 q11EdgeS004G006082F04LogP1_exact hBridge19
theorem q11EdgeS004G006082F04LogP3_exact : (q11EdgeS004G006082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082F04LogP3 := by
  have hBridge1 : q11EdgeS004G006082F04LogP3 = N3.frac (15874657992896021559772262543105159023356667840508292754129) (638761686179484475122254487022410996553385164194990373350140625) := rfl
  have hBridge2 : q11EdgeS004G006082F04LogP2 = N3.frac (631639942047696903136881743209658208481) (741695946925403486449569535477819701350625) := rfl
  have hBridge3 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt4 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge8 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge10 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge9.trans hBridge8
  have hInt11 : (741695946925403486449569535477819701350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (638761686179484475122254487022410996553385164194990373350140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (631639942047696903136881743209658208481 : Int) * (25132447991544653809 : Int) * (638761686179484475122254487022410996553385164194990373350140625 : Int) = (15874657992896021559772262543105159023356667840508292754129 : Int) * 741695946925403486449569535477819701350625 * 861217711688167434225 := rfl
  have hBridge15 : (q11EdgeS004G006082F04LogP2 * (q11EdgeS004G006082F04LogY ^ 2)) = N3.frac (15874657992896021559772262543105159023356667840508292754129) (638761686179484475122254487022410996553385164194990373350140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (638761686179484475122254487022410996553385164194990373350140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (638761686179484475122254487022410996553385164194990373350140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15874657992896021559772262543105159023356667840508292754129 : Int) * 638761686179484475122254487022410996553385164194990373350140625 = (15874657992896021559772262543105159023356667840508292754129 : Int) * 638761686179484475122254487022410996553385164194990373350140625 := rfl
  have hBridge19 : (q11EdgeS004G006082F04LogP2 * (q11EdgeS004G006082F04LogY ^ 2)) = q11EdgeS004G006082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F04LogY ^ 2) 2 q11EdgeS004G006082F04LogP2 q11EdgeS004G006082F04LogP3 q11EdgeS004G006082F04LogP2_exact hBridge19
theorem q11EdgeS004G006082F04LogP4_exact : (q11EdgeS004G006082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082F04LogP4 := by
  have hBridge1 : q11EdgeS004G006082F04LogP4 = N3.frac (398969016390017902264194199252463888764946060294258879752229889149462460327361) (550112877685570945484194928551022717684641395980937153685890373417550466449187890625) := rfl
  have hBridge2 : q11EdgeS004G006082F04LogP3 = N3.frac (15874657992896021559772262543105159023356667840508292754129) (638761686179484475122254487022410996553385164194990373350140625) := rfl
  have hBridge3 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt4 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge8 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge10 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge9.trans hBridge8
  have hInt11 : (638761686179484475122254487022410996553385164194990373350140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (550112877685570945484194928551022717684641395980937153685890373417550466449187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15874657992896021559772262543105159023356667840508292754129 : Int) * (25132447991544653809 : Int) * (550112877685570945484194928551022717684641395980937153685890373417550466449187890625 : Int) = (398969016390017902264194199252463888764946060294258879752229889149462460327361 : Int) * 638761686179484475122254487022410996553385164194990373350140625 * 861217711688167434225 := rfl
  have hBridge15 : (q11EdgeS004G006082F04LogP3 * (q11EdgeS004G006082F04LogY ^ 2)) = N3.frac (398969016390017902264194199252463888764946060294258879752229889149462460327361) (550112877685570945484194928551022717684641395980937153685890373417550466449187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (550112877685570945484194928551022717684641395980937153685890373417550466449187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (550112877685570945484194928551022717684641395980937153685890373417550466449187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (398969016390017902264194199252463888764946060294258879752229889149462460327361 : Int) * 550112877685570945484194928551022717684641395980937153685890373417550466449187890625 = (398969016390017902264194199252463888764946060294258879752229889149462460327361 : Int) * 550112877685570945484194928551022717684641395980937153685890373417550466449187890625 := rfl
  have hBridge19 : (q11EdgeS004G006082F04LogP3 * (q11EdgeS004G006082F04LogY ^ 2)) = q11EdgeS004G006082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F04LogY ^ 2) 3 q11EdgeS004G006082F04LogP3 q11EdgeS004G006082F04LogP4 q11EdgeS004G006082F04LogP3_exact hBridge19
theorem q11EdgeS004G006082F04LogP5_exact : (q11EdgeS004G006082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082F04LogP5 := by
  have hBridge1 : q11EdgeS004G006082F04LogP5 = N3.frac (10027068054659851494663588534282822857929175493916591628681652415013685495153203666101559555568049) (473766953690560154969014756902586105904080583531273497293641468454591739801734742053770436401346181640625) := rfl
  have hBridge2 : q11EdgeS004G006082F04LogP4 = N3.frac (398969016390017902264194199252463888764946060294258879752229889149462460327361) (550112877685570945484194928551022717684641395980937153685890373417550466449187890625) := rfl
  have hBridge3 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt4 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge8 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge10 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge9.trans hBridge8
  have hInt11 : (550112877685570945484194928551022717684641395980937153685890373417550466449187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (473766953690560154969014756902586105904080583531273497293641468454591739801734742053770436401346181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (398969016390017902264194199252463888764946060294258879752229889149462460327361 : Int) * (25132447991544653809 : Int) * (473766953690560154969014756902586105904080583531273497293641468454591739801734742053770436401346181640625 : Int) = (10027068054659851494663588534282822857929175493916591628681652415013685495153203666101559555568049 : Int) * 550112877685570945484194928551022717684641395980937153685890373417550466449187890625 * 861217711688167434225 := rfl
  have hBridge15 : (q11EdgeS004G006082F04LogP4 * (q11EdgeS004G006082F04LogY ^ 2)) = N3.frac (10027068054659851494663588534282822857929175493916591628681652415013685495153203666101559555568049) (473766953690560154969014756902586105904080583531273497293641468454591739801734742053770436401346181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (473766953690560154969014756902586105904080583531273497293641468454591739801734742053770436401346181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473766953690560154969014756902586105904080583531273497293641468454591739801734742053770436401346181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10027068054659851494663588534282822857929175493916591628681652415013685495153203666101559555568049 : Int) * 473766953690560154969014756902586105904080583531273497293641468454591739801734742053770436401346181640625 = (10027068054659851494663588534282822857929175493916591628681652415013685495153203666101559555568049 : Int) * 473766953690560154969014756902586105904080583531273497293641468454591739801734742053770436401346181640625 := rfl
  have hBridge19 : (q11EdgeS004G006082F04LogP4 * (q11EdgeS004G006082F04LogY ^ 2)) = q11EdgeS004G006082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F04LogY ^ 2) 4 q11EdgeS004G006082F04LogP4 q11EdgeS004G006082F04LogP5 q11EdgeS004G006082F04LogP4_exact hBridge19
theorem q11EdgeS004G006082F04LogP6_exact : (q11EdgeS004G006082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082F04LogP6 := by
  have hBridge1 : q11EdgeS004G006082F04LogP6 = N3.frac (252004766391417543694488961195229832630376851615213867284818741175129973896420226307391218669598044546620044046548641) (408016491730858207912047341312911925740930654475492917380551872996449936345015261879962221800223844076602231265004707275390625) := rfl
  have hBridge2 : q11EdgeS004G006082F04LogP5 = N3.frac (10027068054659851494663588534282822857929175493916591628681652415013685495153203666101559555568049) (473766953690560154969014756902586105904080583531273497293641468454591739801734742053770436401346181640625) := rfl
  have hBridge3 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hInt4 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge8 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge10 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge9.trans hBridge8
  have hInt11 : (473766953690560154969014756902586105904080583531273497293641468454591739801734742053770436401346181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (408016491730858207912047341312911925740930654475492917380551872996449936345015261879962221800223844076602231265004707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10027068054659851494663588534282822857929175493916591628681652415013685495153203666101559555568049 : Int) * (25132447991544653809 : Int) * (408016491730858207912047341312911925740930654475492917380551872996449936345015261879962221800223844076602231265004707275390625 : Int) = (252004766391417543694488961195229832630376851615213867284818741175129973896420226307391218669598044546620044046548641 : Int) * 473766953690560154969014756902586105904080583531273497293641468454591739801734742053770436401346181640625 * 861217711688167434225 := rfl
  have hBridge15 : (q11EdgeS004G006082F04LogP5 * (q11EdgeS004G006082F04LogY ^ 2)) = N3.frac (252004766391417543694488961195229832630376851615213867284818741175129973896420226307391218669598044546620044046548641) (408016491730858207912047341312911925740930654475492917380551872996449936345015261879962221800223844076602231265004707275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (408016491730858207912047341312911925740930654475492917380551872996449936345015261879962221800223844076602231265004707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (408016491730858207912047341312911925740930654475492917380551872996449936345015261879962221800223844076602231265004707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (252004766391417543694488961195229832630376851615213867284818741175129973896420226307391218669598044546620044046548641 : Int) * 408016491730858207912047341312911925740930654475492917380551872996449936345015261879962221800223844076602231265004707275390625 = (252004766391417543694488961195229832630376851615213867284818741175129973896420226307391218669598044546620044046548641 : Int) * 408016491730858207912047341312911925740930654475492917380551872996449936345015261879962221800223844076602231265004707275390625 := rfl
  have hBridge19 : (q11EdgeS004G006082F04LogP5 * (q11EdgeS004G006082F04LogY ^ 2)) = q11EdgeS004G006082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F04LogY ^ 2) 5 q11EdgeS004G006082F04LogP5 q11EdgeS004G006082F04LogP6 q11EdgeS004G006082F04LogP5_exact hBridge19
def q11EdgeS004G006082F04LogPositive : QI := ⟨((4193364412539 : Rat) / 1099511627776), ((4193364413019 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082F04LogPositive_exact : logPos q11EdgeS004G006082F04LogArgument q11EdgeS004G006082F04LogK = q11EdgeS004G006082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082F04LogArgument q11EdgeS004G006082F04LogK q11EdgeS004G006082F04LogDown q11EdgeS004G006082F04LogUp q11EdgeS004G006082F04LogY q11EdgeS004G006082F04LogH0 q11EdgeS004G006082F04LogP6 q11EdgeS004G006082F04LogPositive
    q11EdgeS004G006082F04LogDown_exact q11EdgeS004G006082F04LogUp_exact q11EdgeS004G006082F04LogY_exact q11EdgeS004G006082F04LogH0_exact q11EdgeS004G006082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F04LogDown = N3.frac (12166641881) (17179869184) := rfl
  have hBridge5 : q11EdgeS004G006082F04LogUp = N3.frac (778665080385) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G006082F04LogY = N3.frac (-5013227303) (29346511065) := rfl
  have hBridge7 : q11EdgeS004G006082F04LogH0 = N3.frac (584781913685286366980367871811852522899420441381166467531813655336569237738035603977393038160079423712036) (579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875) := rfl
  have hBridge8 : q11EdgeS004G006082F04LogP6 = N3.frac (252004766391417543694488961195229832630376851615213867284818741175129973896420226307391218669598044546620044046548641) (408016491730858207912047341312911925740930654475492917380551872996449936345015261879962221800223844076602231265004707275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (12166641881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12166641880 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (29346511065 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29346511064 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-5013227303 : Int) * 1 < (0 : Int) * 29346511065 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5013227302 rfl
  have hBridge16 : q11EdgeS004G006082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G006082F04LogY) = N3.frac (5013227303) (29346511065) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-5013227303) (29346511065))
  have hInt18 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-5013227303 : Int) * (584781913685286366980367871811852522899420441381166467531813655336569237738035603977393038160079423712036 : Int) * (16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875 : Int) = (-2931644655987666964319657879951183146808807279608374765018551238041520556978218051445562173666231051601684484918908 : Int) * 29346511065 * 579048498955129078295462480658716351660542935427112052247784017000056570868786906954608311157200888671875 := rfl
  have hBridge22 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogH0) = N3.frac (-2931644655987666964319657879951183146808807279608374765018551238041520556978218051445562173666231051601684484918908) (16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2931644655987666964319657879951183146808807279608374765018551238041520556978218051445562173666231051601684484918908 : Int) * (16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875 : Int) = (-5863289311975333928639315759902366293617614559216749530037102476083041113956436102891124347332462103203368969837816 : Int) * 1 * 16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogH0)) = N3.frac (-5863289311975333928639315759902366293617614559216749530037102476083041113956436102891124347332462103203368969837816) (16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (408016491730858207912047341312911925740930654475492917380551872996449936345015261879962221800223844076602231265004707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11973860489282111400436967848643201456126679774962744671237496356696792762667536040354184043842253259670842087422149589334336978759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5013227303 : Int) * (252004766391417543694488961195229832630376851615213867284818741175129973896420226307391218669598044546620044046548641 : Int) * (11973860489282111400436967848643201456126679774962744671237496356696792762667536040354184043842253259670842087422149589334336978759765625 : Int) = (1263357175359591214922407550896033710302725539696569809656471790665251889711211172485652528136872252956525861181220249978745223 : Int) * 29346511065 * 408016491730858207912047341312911925740930654475492917380551872996449936345015261879962221800223844076602231265004707275390625 := rfl
  have hBridge32 : ((-q11EdgeS004G006082F04LogY) * q11EdgeS004G006082F04LogP6) = N3.frac (1263357175359591214922407550896033710302725539696569809656471790665251889711211172485652528136872252956525861181220249978745223) (11973860489282111400436967848643201456126679774962744671237496356696792762667536040354184043842253259670842087422149589334336978759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (29346511065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-5013227303 : Int) * (-5013227303 : Int) * (861217711688167434225 : Int) = (25132447991544653809 : Int) * 29346511065 * 29346511065 := rfl
  have hBridge37 : (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) = N3.frac (25132447991544653809) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G006082F04LogY ^ 2) = (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogY) := pow_two q11EdgeS004G006082F04LogY
  have hBridge39 : (q11EdgeS004G006082F04LogY ^ 2) = N3.frac (25132447991544653809) (861217711688167434225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 861217711688167434225 - (25132447991544653809 : Int) * 1) * (861217711688167434225 : Int) = (836085263696622780416 : Int) * 1 * 861217711688167434225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G006082F04LogY ^ 2)) = N3.frac (836085263696622780416) (861217711688167434225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11973860489282111400436967848643201456126679774962744671237496356696792762667536040354184043842253259670842087422149589334336978759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (861217711688167434225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11624433832211852843740595416213650050715619052853043343499083646764496923909166165198889649905922958858202922304031026472550400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (836085263696622780416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1263357175359591214922407550896033710302725539696569809656471790665251889711211172485652528136872252956525861181220249978745223 : Int) * 861217711688167434225 * (11624433832211852843740595416213650050715619052853043343499083646764496923909166165198889649905922958858202922304031026472550400000000000 : Int) = (1263357175359591214922407550896033710302725539696569809656471790665251889711211172485652528136872252956525861181220249978745223 : Int) * 11973860489282111400436967848643201456126679774962744671237496356696792762667536040354184043842253259670842087422149589334336978759765625 * (836085263696622780416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G006082F04LogY) * q11EdgeS004G006082F04LogP6) / ((1 : Rat) - (q11EdgeS004G006082F04LogY ^ 2))) = N3.frac (1263357175359591214922407550896033710302725539696569809656471790665251889711211172485652528136872252956525861181220249978745223) (11624433832211852843740595416213650050715619052853043343499083646764496923909166165198889649905922958858202922304031026472550400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11624433832211852843740595416213650050715619052853043343499083646764496923909166165198889649905922958858202922304031026472550400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5812216916105926421870297708106825025357809526426521671749541823382248461954583082599444824952961479429101461152015513236275200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1263357175359591214922407550896033710302725539696569809656471790665251889711211172485652528136872252956525861181220249978745223 : Int) * (5812216916105926421870297708106825025357809526426521671749541823382248461954583082599444824952961479429101461152015513236275200000000000 : Int) = (1263357175359591214922407550896033710302725539696569809656471790665251889711211172485652528136872252956525861181220249978745223 : Int) * 1 * 11624433832211852843740595416213650050715619052853043343499083646764496923909166165198889649905922958858202922304031026472550400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G006082F04LogY) * q11EdgeS004G006082F04LogP6) / ((1 : Rat) - (q11EdgeS004G006082F04LogY ^ 2)))) = N3.frac (1263357175359591214922407550896033710302725539696569809656471790665251889711211172485652528136872252956525861181220249978745223) (5812216916105926421870297708106825025357809526426521671749541823382248461954583082599444824952961479429101461152015513236275200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G006082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G006082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G006082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G006082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((778665080385 : Int) * 17179869184 - (12166641881 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS004G006082F04LogUp - q11EdgeS004G006082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (778665080384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12166641881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (778665080384 : Int) = (1 : Int) * 1099511627776 * (12166641881 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G006082F04LogUp - q11EdgeS004G006082F04LogDown) / q11EdgeS004G006082F04LogDown) = N3.frac (1) (778665080384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5812216916105926421870297708106825025357809526426521671749541823382248461954583082599444824952961479429101461152015513236275200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12786877215433038128114654957835015055787180958138347677848992011440946616300082781718778614896515254744023214534434129119805440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5863289311975333928639315759902366293617614559216749530037102476083041113956436102891124347332462103203368969837816 : Int) * 5812216916105926421870297708106825025357809526426521671749541823382248461954583082599444824952961479429101461152015513236275200000000000 - (1263357175359591214922407550896033710302725539696569809656471790665251889711211172485652528136872252956525861181220249978745223 : Int) * 16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875) * (12786877215433038128114654957835015055787180958138347677848992011440946616300082781718778614896515254744023214534434129119805440000000000 : Int) = (-4411988814258624103908909157082412519848189666765649742095507985501771386181783639568500242007916644366428412135591235393813070204149801 : Int) * 16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875 * 5812216916105926421870297708106825025357809526426521671749541823382248461954583082599444824952961479429101461152015513236275200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F04LogY) * q11EdgeS004G006082F04LogP6) / ((1 : Rat) - (q11EdgeS004G006082F04LogY ^ 2))))) = N3.frac (-4411988814258624103908909157082412519848189666765649742095507985501771386181783639568500242007916644366428412135591235393813070204149801) (12786877215433038128114654957835015055787180958138347677848992011440946616300082781718778614896515254744023214534434129119805440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G006082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12786877215433038128114654957835015055787180958138347677848992011440946616300082781718778614896515254744023214534434129119805440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (624359239034816314849348386613037844520858445221599007707470313058639971499027479576112237055493908923048008522189166460928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4411988814258624103908909157082412519848189666765649742095507985501771386181783639568500242007916644366428412135591235393813070204149801 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 12786877215433038128114654957835015055787180958138347677848992011440946616300082781718778614896515254744023214534434129119805440000000000) * (624359239034816314849348386613037844520858445221599007707470313058639971499027479576112237055493908923048008522189166460928000000000000000000000 : Int) = (2381207935839993386393507864299065369653959807814050393706525457740859937920852304025695099186740721442172411349369769411160605824695884803800731 : Int) * 12786877215433038128114654957835015055787180958138347677848992011440946616300082781718778614896515254744023214534434129119805440000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F04LogY) * q11EdgeS004G006082F04LogP6) / ((1 : Rat) - (q11EdgeS004G006082F04LogY ^ 2))))) + ((q11EdgeS004G006082F04LogK : Rat) * L2.lo)) = N3.frac (2381207935839993386393507864299065369653959807814050393706525457740859937920852304025695099186740721442172411349369769411160605824695884803800731) (624359239034816314849348386613037844520858445221599007707470313058639971499027479576112237055493908923048008522189166460928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5812216916105926421870297708106825025357809526426521671749541823382248461954583082599444824952961479429101461152015513236275200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (63934386077165190640573274789175075278935904790691738389244960057204733081500413908593893074482576273720116072672170645599027200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5863289311975333928639315759902366293617614559216749530037102476083041113956436102891124347332462103203368969837816 : Int) * 5812216916105926421870297708106825025357809526426521671749541823382248461954583082599444824952961479429101461152015513236275200000000000 + (1263357175359591214922407550896033710302725539696569809656471790665251889711211172485652528136872252956525861181220249978745223 : Int) * 16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875) * (63934386077165190640573274789175075278935904790691738389244960057204733081500413908593893074482576273720116072672170645599027200000000000 : Int) = (-22059944043499262661633539057119096479528206707168286837153004115066477536273376624195855415355227602820952495634387230982219851488354099 : Int) * 16993053181758336434701041027943367902702554378419324342284451776622308262626811628070538256115758833837012841796875 * 5812216916105926421870297708106825025357809526426521671749541823382248461954583082599444824952961479429101461152015513236275200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F04LogY) * q11EdgeS004G006082F04LogP6) / ((1 : Rat) - (q11EdgeS004G006082F04LogY ^ 2))))) = N3.frac (-22059944043499262661633539057119096479528206707168286837153004115066477536273376624195855415355227602820952495634387230982219851488354099) (63934386077165190640573274789175075278935904790691738389244960057204733081500413908593893074482576273720116072672170645599027200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (63934386077165190640573274789175075278935904790691738389244960057204733081500413908593893074482576273720116072672170645599027200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (778665080384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (63934386077165190640573274789175075278935904790691738389244960057204733081500413908593893074482576273720116072672170645599027200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-22059944043499262661633539057119096479528206707168286837153004115066477536273376624195855415355227602820952495634387230982219851488354099 : Int) * 778665080384 + (1 : Int) * 63934386077165190640573274789175075278935904790691738389244960057204733081500413908593893074482576273720116072672170645599027200000000000) * (63934386077165190640573274789175075278935904790691738389244960057204733081500413908593893074482576273720116072672170645599027200000000000 : Int) = (-22059944043417154977999343158511389492432014346475807808448159933063883052174759473947341088485497690755926682430140029088639051488354099 : Int) * 63934386077165190640573274789175075278935904790691738389244960057204733081500413908593893074482576273720116072672170645599027200000000000 * 778665080384 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F04LogY) * q11EdgeS004G006082F04LogP6) / ((1 : Rat) - (q11EdgeS004G006082F04LogY ^ 2))))) + ((q11EdgeS004G006082F04LogUp - q11EdgeS004G006082F04LogDown) / q11EdgeS004G006082F04LogDown)) = N3.frac (-22059944043417154977999343158511389492432014346475807808448159933063883052174759473947341088485497690755926682430140029088639051488354099) (63934386077165190640573274789175075278935904790691738389244960057204733081500413908593893074482576273720116072672170645599027200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G006082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (63934386077165190640573274789175075278935904790691738389244960057204733081500413908593893074482576273720116072672170645599027200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (624359239034816314849348386613037844520858445221599007707470313058639971499027479576112237055493908923048008522189166460928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22059944043417154977999343158511389492432014346475807808448159933063883052174759473947341088485497690755926682430140029088639051488354099 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 63934386077165190640573274789175075278935904790691738389244960057204733081500413908593893074482576273720116072672170645599027200000000000) * (624359239034816314849348386613037844520858445221599007707470313058639971499027479576112237055493908923048008522189166460928000000000000000000000 : Int) = (2381207936112219612388906389136601153351736894103967301457531272420441230001610394692085612077786502834045250574904062433843681957200063806472549 : Int) * 63934386077165190640573274789175075278935904790691738389244960057204733081500413908593893074482576273720116072672170645599027200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F04LogY) * q11EdgeS004G006082F04LogP6) / ((1 : Rat) - (q11EdgeS004G006082F04LogY ^ 2))))) + ((q11EdgeS004G006082F04LogUp - q11EdgeS004G006082F04LogDown) / q11EdgeS004G006082F04LogDown)) + ((q11EdgeS004G006082F04LogK : Rat) * L2.hi)) = N3.frac (2381207936112219612388906389136601153351736894103967301457531272420441230001610394692085612077786502834045250574904062433843681957200063806472549) (624359239034816314849348386613037844520858445221599007707470313058639971499027479576112237055493908923048008522189166460928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (624359239034816314849348386613037844520858445221599007707470313058639971499027479576112237055493908923048008522189166460928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4193364412539 : Int) * 624359239034816314849348386613037844520858445221599007707470313058639971499027479576112237055493908923048008522189166460928000000000000000000000 ≤ (2381207935839993386393507864299065369653959807814050393706525457740859937920852304025695099186740721442172411349369769411160605824695884803800731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30504668589702437593789056272108055059238078493889592910185586059555750070344558938741895357591842440972234331546314901487200795524133348704256 rfl
  have hInt115 : (2381207935839993386393507864299065369653959807814050393706525457740859937920852304025695099186740721442172411349369769411160605824695884803800731 : Int) * 1099511627776 < ((4193364412539 : Int)+1) * 624359239034816314849348386613037844520858445221599007707470313058639971499027479576112237055493908923048008522189166460928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593854570445113877255559330340929789461620366727709414797284726999084221428682920637370341697902066482075774190642851559440799204475866651295743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F04LogY) * q11EdgeS004G006082F04LogP6) / ((1 : Rat) - (q11EdgeS004G006082F04LogY ^ 2))))) + ((q11EdgeS004G006082F04LogK : Rat) * L2.lo))) = N3.frac (4193364412539) 1099511627776 := root129_rdn_cert (4193364412539 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (624359239034816314849348386613037844520858445221599007707470313058639971499027479576112237055493908923048008522189166460928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4193364413019 : Int)-1) * 624359239034816314849348386613037844520858445221599007707470313058639971499027479576112237055493908923048008522189166460928000000000000000000000 < (2381207936112219612388906389136601153351736894103967301457531272420441230001610394692085612077786502834045250574904062433843681957200063806472549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278330038430565554704047346817709108988994714440799500619327956802635718721007245298239178891965862370929856882563909533579719145694995649921023 rfl
  have hInt119 : (2381207936112219612388906389136601153351736894103967301457531272420441230001610394692085612077786502834045250574904062433843681957200063806472549 : Int) * 1099511627776 ≤ (4193364413019 : Int) * 624359239034816314849348386613037844520858445221599007707470313058639971499027479576112237055493908923048008522189166460928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346029200604250760145301039795328735531863730780799507088142356256004252778020234277873058163528046552118151639625256927348280854305004350078976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F04LogY) * q11EdgeS004G006082F04LogP6) / ((1 : Rat) - (q11EdgeS004G006082F04LogY ^ 2))))) + ((q11EdgeS004G006082F04LogUp - q11EdgeS004G006082F04LogDown) / q11EdgeS004G006082F04LogDown)) + ((q11EdgeS004G006082F04LogK : Rat) * L2.hi))) = N3.frac (4193364413019) 1099511627776 := root129_rup_cert (4193364413019 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G006082F04LogPositive.lo = N3.frac (4193364412539) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G006082F04LogPositive.hi = N3.frac (4193364413019) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4193364412539 : Int) * 1099511627776 = (4193364412539 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F04LogY) * q11EdgeS004G006082F04LogP6) / ((1 : Rat) - (q11EdgeS004G006082F04LogY ^ 2))))) + ((q11EdgeS004G006082F04LogK : Rat) * L2.lo))) = q11EdgeS004G006082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4193364413019 : Int) * 1099511627776 = (4193364413019 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G006082F04LogY * q11EdgeS004G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F04LogY) * q11EdgeS004G006082F04LogP6) / ((1 : Rat) - (q11EdgeS004G006082F04LogY ^ 2))))) + ((q11EdgeS004G006082F04LogUp - q11EdgeS004G006082F04LogDown) / q11EdgeS004G006082F04LogDown)) + ((q11EdgeS004G006082F04LogK : Rat) * L2.hi))) = q11EdgeS004G006082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G006082F04LogValue : QI := ⟨((4193364412539 : Rat) / 1099511627776), ((4193364413019 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082F04LogValue_exact : logI q11EdgeS004G006082F04LogArgument = q11EdgeS004G006082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082F04LogArgument q11EdgeS004G006082F04LogK q11EdgeS004G006082F04LogPositive q11EdgeS004G006082F04LogValue q11EdgeS004G006082F04LogK_exact q11EdgeS004G006082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F04LogArgument = N3.frac (83529808616807058182641081416371366710048921) (1842937639238312068403657790713748025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt7 : (0 : Int) * 1842937639238312068403657790713748025000000 < (83529808616807058182641081416371366710048921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83529808616807058182641081416371366710048920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082F04LogPositive.lo = N3.frac (4193364412539) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G006082F04LogPositive.hi = N3.frac (4193364413019) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G006082F04LogValue.lo = N3.frac (4193364412539) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G006082F04LogValue.hi = N3.frac (4193364413019) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4193364412539 : Int) * 1099511627776 = (4193364412539 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G006082F04LogPositive.lo = q11EdgeS004G006082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4193364413019 : Int) * 1099511627776 = (4193364413019 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G006082F04LogPositive.hi = q11EdgeS004G006082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082F04AtanMagnitude : Rat := ((9100813999713482446661 : Rat) / 839638707675000000000)
def q11EdgeS004G006082F04AtanReduced : Rat := ((839638707675000000000 : Rat) / 9100813999713482446661)
def q11EdgeS004G006082F04AtanRatio : Rat := ((839638707675000000000 : Rat) / 9100813999713482446661)
def q11EdgeS004G006082F04AtanDown : Rat := ((101440653797 : Rat) / 1099511627776)
def q11EdgeS004G006082F04AtanUp : Rat := ((50720326899 : Rat) / 549755813888)
def q11EdgeS004G006082F04AtanIndex : Nat := 0
theorem q11EdgeS004G006082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082F04AtanArgument = q11EdgeS004G006082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082F04AtanArgument = N3.frac (9100813999713482446661) (839638707675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (0 : Int) * 839638707675000000000 ≤ (9100813999713482446661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9100813999713482446661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082F04AtanMagnitude = N3.frac (9100813999713482446661) (839638707675000000000) := rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9100813999713482446661 : Int) * 839638707675000000000 = (9100813999713482446661 : Int) * 839638707675000000000 := rfl
  have hBridge11 : q11EdgeS004G006082F04AtanArgument = q11EdgeS004G006082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082F04AtanMagnitude = q11EdgeS004G006082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G006082F04AtanMagnitude = N3.frac (9100813999713482446661) (839638707675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (1 : Int) * 839638707675000000000 < (9100813999713482446661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8261175292038482446660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9100813999713482446661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9100813999713482446661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 839638707675000000000 * (9100813999713482446661 : Int) = (839638707675000000000 : Int) * 1 * (9100813999713482446661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082F04AtanMagnitude) = N3.frac (839638707675000000000) (9100813999713482446661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082F04AtanReduced = N3.frac (839638707675000000000) (9100813999713482446661) := rfl
  have hInt14 : (9100813999713482446661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9100813999713482446661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (839638707675000000000 : Int) * 9100813999713482446661 = (839638707675000000000 : Int) * 9100813999713482446661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082F04AtanMagnitude) = q11EdgeS004G006082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082F04AtanIndex_exact : atIdx q11EdgeS004G006082F04AtanReduced = q11EdgeS004G006082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G006082F04AtanReduced = N3.frac (839638707675000000000) (9100813999713482446661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9100813999713482446661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9100813999713482446660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (839638707675000000000 : Int) * 8 < (1 : Int) * 9100813999713482446661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2383704338313482446660 rfl
  have hBridge13 : q11EdgeS004G006082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G006082F04AtanIndex]
theorem q11EdgeS004G006082F04AtanRatio_exact : (q11EdgeS004G006082F04AtanReduced - (q11EdgeS004G006082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082F04AtanReduced * ((q11EdgeS004G006082F04AtanIndex : Rat) / 4)) = q11EdgeS004G006082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G006082F04AtanReduced = N3.frac (839638707675000000000) (9100813999713482446661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G006082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G006082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G006082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9100813999713482446661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9100813999713482446661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((839638707675000000000 : Int) * 1 - (0 : Int) * 9100813999713482446661) * (9100813999713482446661 : Int) = (839638707675000000000 : Int) * 9100813999713482446661 * 1 := rfl
  have hBridge16 : (q11EdgeS004G006082F04AtanReduced - ((q11EdgeS004G006082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (839638707675000000000) (9100813999713482446661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9100813999713482446661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (839638707675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9100813999713482446661 * 1 := rfl
  have hBridge22 : (q11EdgeS004G006082F04AtanReduced * ((q11EdgeS004G006082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082F04AtanReduced * ((q11EdgeS004G006082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9100813999713482446661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9100813999713482446661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (839638707675000000000 : Int) * 1 * (9100813999713482446661 : Int) = (839638707675000000000 : Int) * 9100813999713482446661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082F04AtanReduced - ((q11EdgeS004G006082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082F04AtanReduced * ((q11EdgeS004G006082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (839638707675000000000) (9100813999713482446661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082F04AtanRatio = N3.frac (839638707675000000000) (9100813999713482446661) := rfl
  have hInt35 : (9100813999713482446661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9100813999713482446661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (839638707675000000000 : Int) * 9100813999713482446661 = (839638707675000000000 : Int) * 9100813999713482446661 := rfl
  have hBridge38 : ((q11EdgeS004G006082F04AtanReduced - ((q11EdgeS004G006082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082F04AtanReduced * ((q11EdgeS004G006082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082F04AtanDown_exact : rdn q11EdgeS004G006082F04AtanRatio = q11EdgeS004G006082F04AtanDown := by
  have hBridge1 : q11EdgeS004G006082F04AtanRatio = N3.frac (839638707675000000000) (9100813999713482446661) := rfl
  have hInt2 : 0 < (9100813999713482446661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101440653797 : Int) * 9100813999713482446661 ≤ (839638707675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3650044315824980378183 rfl
  have hInt4 : (839638707675000000000 : Int) * 1099511627776 < ((101440653797 : Int)+1) * 9100813999713482446661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5450769683888502068477 rfl
  have hBridge5 : (rdn q11EdgeS004G006082F04AtanRatio) = N3.frac (101440653797) 1099511627776 := root129_rdn_cert (101440653797 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101440653797 : Int) * 1099511627776 = (101440653797 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082F04AtanRatio) = q11EdgeS004G006082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082F04AtanUp_exact : rup q11EdgeS004G006082F04AtanRatio = q11EdgeS004G006082F04AtanUp := by
  have hBridge1 : q11EdgeS004G006082F04AtanRatio = N3.frac (839638707675000000000) (9100813999713482446661) := rfl
  have hInt2 : 0 < (9100813999713482446661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101440653798 : Int)-1) * 9100813999713482446661 < (839638707675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3650044315824980378182 rfl
  have hInt4 : (839638707675000000000 : Int) * 1099511627776 ≤ (101440653798 : Int) * 9100813999713482446661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5450769683888502068478 rfl
  have hBridge5 : (rup q11EdgeS004G006082F04AtanRatio) = N3.frac (101440653798) 1099511627776 := root129_rup_cert (101440653798 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082F04AtanUp = N3.frac (50720326899) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101440653798 : Int) * 549755813888 = (50720326899 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082F04AtanRatio) = q11EdgeS004G006082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082F04AtanH0 : Rat := ((1274605441268757863663965327813417666673013653323821029864435803581759902611324039089179945648048605131109218440004374684539 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G006082F04AtanH1 : Rat := ((350648791592452285626532629931109748902120139356993132977967266810266693760144425310936546684391309 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G006082F04AtanH2 : Rat := ((173861368012535767462380166519189192267835653636204680909966411363870767659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G006082F04AtanH3 : Rat := ((143737445668229318823046183683381561925640859310159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G006082F04AtanH4 : Rat := ((13205572159576055627113055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G006082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082F04AtanP1 : Rat := ((10290206242762810517209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G006082F04AtanP2 : Rat := ((105888344518594717655876480322320662085149681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G006082F04AtanP3 : Rat := ((1089612903801062591539361782486668710947067918202829146561791360329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G006082F04AtanP4 : Rat := ((11212341504888607988397125920336487119954035941033668104916029301815007105268112174401761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G006082F04AtanP5 : Rat := ((115377306549593319459363185181867775196284599264803300445850103000585131231136383712992772214362598918570405049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G006082F04AtanP6 : Rat := ((1187256280129783681345515736728865681089814760889275529810434019655713184414591027220803644926044077829332290051028230608308314988241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G006082F04AtanH6_exact : hsum (-q11EdgeS004G006082F04AtanDown ^ 2) 6 0 = q11EdgeS004G006082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101440653797 : Int) * (101440653797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04AtanDown ^ 2) = (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) := pow_two q11EdgeS004G006082F04AtanDown
  have hBridge8 : (q11EdgeS004G006082F04AtanDown ^ 2) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F04AtanDown ^ 2)) = N3.frac (-10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082F04AtanH5_exact : hsum (-q11EdgeS004G006082F04AtanDown ^ 2) 5 1 = q11EdgeS004G006082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101440653797 : Int) * (101440653797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04AtanDown ^ 2) = (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) := pow_two q11EdgeS004G006082F04AtanDown
  have hBridge8 : (q11EdgeS004G006082F04AtanDown ^ 2) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F04AtanDown ^ 2)) = N3.frac (-10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10290206242762810517209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH6)) = q11EdgeS004G006082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F04AtanDown ^ 2) 5 0 q11EdgeS004G006082F04AtanH6 q11EdgeS004G006082F04AtanH5 q11EdgeS004G006082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7168147c531adf5b : q11EdgeS004G006082F04AtanH4 = N3.frac (13205572159576055627113055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanH4_exact : hsum (-q11EdgeS004G006082F04AtanDown ^ 2) 4 2 = q11EdgeS004G006082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101440653797 : Int) * (101440653797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04AtanDown ^ 2) = (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) := pow_two q11EdgeS004G006082F04AtanDown
  have hBridge8 : (q11EdgeS004G006082F04AtanDown ^ 2) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F04AtanDown ^ 2)) = N3.frac (-10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F04AtanH4 = N3.frac (13205572159576055627113055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7168147c531adf5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10290206242762810517209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10290206242762810517209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH5) = N3.frac (-10290206242762810517209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10290206242762810517209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13205572159576055627113055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH5)) = N3.frac (13205572159576055627113055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13205572159576055627113055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13205572159576055627113055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH5)) = q11EdgeS004G006082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F04AtanDown ^ 2) 4 1 q11EdgeS004G006082F04AtanH5 q11EdgeS004G006082F04AtanH4 q11EdgeS004G006082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d25866e64b065d79 : q11EdgeS004G006082F04AtanH3 = N3.frac (143737445668229318823046183683381561925640859310159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanH3_exact : hsum (-q11EdgeS004G006082F04AtanDown ^ 2) 3 3 = q11EdgeS004G006082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101440653797 : Int) * (101440653797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04AtanDown ^ 2) = (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) := pow_two q11EdgeS004G006082F04AtanDown
  have hBridge8 : (q11EdgeS004G006082F04AtanDown ^ 2) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F04AtanDown ^ 2)) = N3.frac (-10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F04AtanH3 = N3.frac (143737445668229318823046183683381561925640859310159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d25866e64b065d79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F04AtanH4 = N3.frac (13205572159576055627113055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7168147c531adf5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10290206242762810517209 : Int) * (13205572159576055627113055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-135888061075724297016944965075779574328066063495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH4) = N3.frac (-135888061075724297016944965075779574328066063495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-135888061075724297016944965075779574328066063495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143737445668229318823046183683381561925640859310159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH4)) = N3.frac (143737445668229318823046183683381561925640859310159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143737445668229318823046183683381561925640859310159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143737445668229318823046183683381561925640859310159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH4)) = q11EdgeS004G006082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F04AtanDown ^ 2) 3 2 q11EdgeS004G006082F04AtanH4 q11EdgeS004G006082F04AtanH3 q11EdgeS004G006082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2a484b8740f6f5dd : q11EdgeS004G006082F04AtanH2 = N3.frac (173861368012535767462380166519189192267835653636204680909966411363870767659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanH2_exact : hsum (-q11EdgeS004G006082F04AtanDown ^ 2) 2 4 = q11EdgeS004G006082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101440653797 : Int) * (101440653797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04AtanDown ^ 2) = (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) := pow_two q11EdgeS004G006082F04AtanDown
  have hBridge8 : (q11EdgeS004G006082F04AtanDown ^ 2) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F04AtanDown ^ 2)) = N3.frac (-10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F04AtanH2 = N3.frac (173861368012535767462380166519189192267835653636204680909966411363870767659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a484b8740f6f5dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F04AtanH3 = N3.frac (143737445668229318823046183683381561925640859310159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d25866e64b065d79
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10290206242762810517209 : Int) * (143737445668229318823046183683381561925640859310159 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-211298280104856233273257210871948159817050430896319188814520512819718033 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH3) = N3.frac (-211298280104856233273257210871948159817050430896319188814520512819718033) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-211298280104856233273257210871948159817050430896319188814520512819718033 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173861368012535767462380166519189192267835653636204680909966411363870767659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH3)) = N3.frac (173861368012535767462380166519189192267835653636204680909966411363870767659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173861368012535767462380166519189192267835653636204680909966411363870767659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173861368012535767462380166519189192267835653636204680909966411363870767659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH3)) = q11EdgeS004G006082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F04AtanDown ^ 2) 2 3 q11EdgeS004G006082F04AtanH3 q11EdgeS004G006082F04AtanH2 q11EdgeS004G006082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a485e1c1f48235ff : q11EdgeS004G006082F04AtanH1 = N3.frac (350648791592452285626532629931109748902120139356993132977967266810266693760144425310936546684391309) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanH1_exact : hsum (-q11EdgeS004G006082F04AtanDown ^ 2) 1 5 = q11EdgeS004G006082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101440653797 : Int) * (101440653797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04AtanDown ^ 2) = (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) := pow_two q11EdgeS004G006082F04AtanDown
  have hBridge8 : (q11EdgeS004G006082F04AtanDown ^ 2) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F04AtanDown ^ 2)) = N3.frac (-10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F04AtanH1 = N3.frac (350648791592452285626532629931109748902120139356993132977967266810266693760144425310936546684391309) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a485e1c1f48235ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F04AtanH2 = N3.frac (173861368012535767462380166519189192267835653636204680909966411363870767659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a484b8740f6f5dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10290206242762810517209 : Int) * (173861368012535767462380166519189192267835653636204680909966411363870767659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1789069334497877968645951586866350007326106831854574063294598480399560993661265442852197660143731 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH2) = N3.frac (-1789069334497877968645951586866350007326106831854574063294598480399560993661265442852197660143731) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1789069334497877968645951586866350007326106831854574063294598480399560993661265442852197660143731 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350648791592452285626532629931109748902120139356993132977967266810266693760144425310936546684391309 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH2)) = N3.frac (350648791592452285626532629931109748902120139356993132977967266810266693760144425310936546684391309) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350648791592452285626532629931109748902120139356993132977967266810266693760144425310936546684391309 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350648791592452285626532629931109748902120139356993132977967266810266693760144425310936546684391309 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH2)) = q11EdgeS004G006082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F04AtanDown ^ 2) 1 4 q11EdgeS004G006082F04AtanH2 q11EdgeS004G006082F04AtanH1 q11EdgeS004G006082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_91974f857b2c7eb2 : q11EdgeS004G006082F04AtanH0 = N3.frac (1274605441268757863663965327813417666673013653323821029864435803581759902611324039089179945648048605131109218440004374684539) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanH0_exact : hsum (-q11EdgeS004G006082F04AtanDown ^ 2) 0 6 = q11EdgeS004G006082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101440653797 : Int) * (101440653797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F04AtanDown ^ 2) = (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) := pow_two q11EdgeS004G006082F04AtanDown
  have hBridge8 : (q11EdgeS004G006082F04AtanDown ^ 2) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F04AtanDown ^ 2)) = N3.frac (-10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F04AtanH0 = N3.frac (1274605441268757863663965327813417666673013653323821029864435803581759902611324039089179945648048605131109218440004374684539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91974f857b2c7eb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F04AtanH1 = N3.frac (350648791592452285626532629931109748902120139356993132977967266810266693760144425310936546684391309) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a485e1c1f48235ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10290206242762810517209 : Int) * (350648791592452285626532629931109748902120139356993132977967266810266693760144425310936546684391309 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3608248384261888215714662328073211120190714126644608986740577905860670287012352252494504225619621429662851686505634536581 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH1) = N3.frac (-3608248384261888215714662328073211120190714126644608986740577905860670287012352252494504225619621429662851686505634536581) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3608248384261888215714662328073211120190714126644608986740577905860670287012352252494504225619621429662851686505634536581 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274605441268757863663965327813417666673013653323821029864435803581759902611324039089179945648048605131109218440004374684539 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH1)) = N3.frac (1274605441268757863663965327813417666673013653323821029864435803581759902611324039089179945648048605131109218440004374684539) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274605441268757863663965327813417666673013653323821029864435803581759902611324039089179945648048605131109218440004374684539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274605441268757863663965327813417666673013653323821029864435803581759902611324039089179945648048605131109218440004374684539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082F04AtanDown ^ 2)) * q11EdgeS004G006082F04AtanH1)) = q11EdgeS004G006082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F04AtanDown ^ 2) 0 5 q11EdgeS004G006082F04AtanH1 q11EdgeS004G006082F04AtanH0 q11EdgeS004G006082F04AtanH1_exact hBridge33
theorem q11EdgeS004G006082F04AtanP0_exact : (q11EdgeS004G006082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G006082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4294539e529b5c62 : q11EdgeS004G006082F04AtanP1 = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanP1_exact : (q11EdgeS004G006082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G006082F04AtanP1 = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4294539e529b5c62
  have hBridge2 : q11EdgeS004G006082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101440653797 : Int) * (101440653797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F04AtanDown ^ 2) = (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) := pow_two q11EdgeS004G006082F04AtanDown
  have hBridge10 : (q11EdgeS004G006082F04AtanDown ^ 2) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10290206242762810517209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F04AtanP0 * (q11EdgeS004G006082F04AtanDown ^ 2)) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10290206242762810517209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10290206242762810517209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F04AtanP0 * (q11EdgeS004G006082F04AtanDown ^ 2)) = q11EdgeS004G006082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F04AtanDown ^ 2) 0 q11EdgeS004G006082F04AtanP0 q11EdgeS004G006082F04AtanP1 q11EdgeS004G006082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_660ffa4ea82f9b85 : q11EdgeS004G006082F04AtanP2 = N3.frac (105888344518594717655876480322320662085149681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanP2_exact : (q11EdgeS004G006082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G006082F04AtanP2 = N3.frac (105888344518594717655876480322320662085149681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_660ffa4ea82f9b85
  have hBridge2 : q11EdgeS004G006082F04AtanP1 = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4294539e529b5c62
  have hBridge3 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101440653797 : Int) * (101440653797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F04AtanDown ^ 2) = (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) := pow_two q11EdgeS004G006082F04AtanDown
  have hBridge10 : (q11EdgeS004G006082F04AtanDown ^ 2) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10290206242762810517209 : Int) * (10290206242762810517209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (105888344518594717655876480322320662085149681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F04AtanP1 * (q11EdgeS004G006082F04AtanDown ^ 2)) = N3.frac (105888344518594717655876480322320662085149681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105888344518594717655876480322320662085149681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (105888344518594717655876480322320662085149681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F04AtanP1 * (q11EdgeS004G006082F04AtanDown ^ 2)) = q11EdgeS004G006082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F04AtanDown ^ 2) 1 q11EdgeS004G006082F04AtanP1 q11EdgeS004G006082F04AtanP2 q11EdgeS004G006082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_553b64f5d46b34da : q11EdgeS004G006082F04AtanP3 = N3.frac (1089612903801062591539361782486668710947067918202829146561791360329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanP3_exact : (q11EdgeS004G006082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G006082F04AtanP3 = N3.frac (1089612903801062591539361782486668710947067918202829146561791360329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_553b64f5d46b34da
  have hBridge2 : q11EdgeS004G006082F04AtanP2 = N3.frac (105888344518594717655876480322320662085149681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_660ffa4ea82f9b85
  have hBridge3 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101440653797 : Int) * (101440653797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F04AtanDown ^ 2) = (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) := pow_two q11EdgeS004G006082F04AtanDown
  have hBridge10 : (q11EdgeS004G006082F04AtanDown ^ 2) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105888344518594717655876480322320662085149681 : Int) * (10290206242762810517209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1089612903801062591539361782486668710947067918202829146561791360329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F04AtanP2 * (q11EdgeS004G006082F04AtanDown ^ 2)) = N3.frac (1089612903801062591539361782486668710947067918202829146561791360329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1089612903801062591539361782486668710947067918202829146561791360329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1089612903801062591539361782486668710947067918202829146561791360329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F04AtanP2 * (q11EdgeS004G006082F04AtanDown ^ 2)) = q11EdgeS004G006082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F04AtanDown ^ 2) 2 q11EdgeS004G006082F04AtanP2 q11EdgeS004G006082F04AtanP3 q11EdgeS004G006082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bbb93494e29abeb9 : q11EdgeS004G006082F04AtanP4 = N3.frac (11212341504888607988397125920336487119954035941033668104916029301815007105268112174401761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanP4_exact : (q11EdgeS004G006082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G006082F04AtanP4 = N3.frac (11212341504888607988397125920336487119954035941033668104916029301815007105268112174401761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bbb93494e29abeb9
  have hBridge2 : q11EdgeS004G006082F04AtanP3 = N3.frac (1089612903801062591539361782486668710947067918202829146561791360329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_553b64f5d46b34da
  have hBridge3 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101440653797 : Int) * (101440653797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F04AtanDown ^ 2) = (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) := pow_two q11EdgeS004G006082F04AtanDown
  have hBridge10 : (q11EdgeS004G006082F04AtanDown ^ 2) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1089612903801062591539361782486668710947067918202829146561791360329 : Int) * (10290206242762810517209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11212341504888607988397125920336487119954035941033668104916029301815007105268112174401761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F04AtanP3 * (q11EdgeS004G006082F04AtanDown ^ 2)) = N3.frac (11212341504888607988397125920336487119954035941033668104916029301815007105268112174401761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11212341504888607988397125920336487119954035941033668104916029301815007105268112174401761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11212341504888607988397125920336487119954035941033668104916029301815007105268112174401761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F04AtanP3 * (q11EdgeS004G006082F04AtanDown ^ 2)) = q11EdgeS004G006082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F04AtanDown ^ 2) 3 q11EdgeS004G006082F04AtanP3 q11EdgeS004G006082F04AtanP4 q11EdgeS004G006082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1906c87d8c70eb97 : q11EdgeS004G006082F04AtanP5 = N3.frac (115377306549593319459363185181867775196284599264803300445850103000585131231136383712992772214362598918570405049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanP5_exact : (q11EdgeS004G006082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G006082F04AtanP5 = N3.frac (115377306549593319459363185181867775196284599264803300445850103000585131231136383712992772214362598918570405049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1906c87d8c70eb97
  have hBridge2 : q11EdgeS004G006082F04AtanP4 = N3.frac (11212341504888607988397125920336487119954035941033668104916029301815007105268112174401761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bbb93494e29abeb9
  have hBridge3 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101440653797 : Int) * (101440653797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F04AtanDown ^ 2) = (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) := pow_two q11EdgeS004G006082F04AtanDown
  have hBridge10 : (q11EdgeS004G006082F04AtanDown ^ 2) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11212341504888607988397125920336487119954035941033668104916029301815007105268112174401761 : Int) * (10290206242762810517209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (115377306549593319459363185181867775196284599264803300445850103000585131231136383712992772214362598918570405049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F04AtanP4 * (q11EdgeS004G006082F04AtanDown ^ 2)) = N3.frac (115377306549593319459363185181867775196284599264803300445850103000585131231136383712992772214362598918570405049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115377306549593319459363185181867775196284599264803300445850103000585131231136383712992772214362598918570405049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (115377306549593319459363185181867775196284599264803300445850103000585131231136383712992772214362598918570405049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F04AtanP4 * (q11EdgeS004G006082F04AtanDown ^ 2)) = q11EdgeS004G006082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F04AtanDown ^ 2) 4 q11EdgeS004G006082F04AtanP4 q11EdgeS004G006082F04AtanP5 q11EdgeS004G006082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5c48f3bf9d2fc66c : q11EdgeS004G006082F04AtanP6 = N3.frac (1187256280129783681345515736728865681089814760889275529810434019655713184414591027220803644926044077829332290051028230608308314988241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanP6_exact : (q11EdgeS004G006082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G006082F04AtanP6 = N3.frac (1187256280129783681345515736728865681089814760889275529810434019655713184414591027220803644926044077829332290051028230608308314988241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5c48f3bf9d2fc66c
  have hBridge2 : q11EdgeS004G006082F04AtanP5 = N3.frac (115377306549593319459363185181867775196284599264803300445850103000585131231136383712992772214362598918570405049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1906c87d8c70eb97
  have hBridge3 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101440653797 : Int) * (101440653797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10290206242762810517209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F04AtanDown ^ 2) = (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanDown) := pow_two q11EdgeS004G006082F04AtanDown
  have hBridge10 : (q11EdgeS004G006082F04AtanDown ^ 2) = N3.frac (10290206242762810517209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115377306549593319459363185181867775196284599264803300445850103000585131231136383712992772214362598918570405049 : Int) * (10290206242762810517209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1187256280129783681345515736728865681089814760889275529810434019655713184414591027220803644926044077829332290051028230608308314988241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F04AtanP5 * (q11EdgeS004G006082F04AtanDown ^ 2)) = N3.frac (1187256280129783681345515736728865681089814760889275529810434019655713184414591027220803644926044077829332290051028230608308314988241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1187256280129783681345515736728865681089814760889275529810434019655713184414591027220803644926044077829332290051028230608308314988241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1187256280129783681345515736728865681089814760889275529810434019655713184414591027220803644926044077829332290051028230608308314988241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F04AtanP5 * (q11EdgeS004G006082F04AtanDown ^ 2)) = q11EdgeS004G006082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F04AtanDown ^ 2) 5 q11EdgeS004G006082F04AtanP5 q11EdgeS004G006082F04AtanP6 q11EdgeS004G006082F04AtanP5_exact hBridge19
def q11EdgeS004G006082F04AtanSeries : QI := ⟨((2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789 : Rat) / (6435 * 2 ^ 520)), ((2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G006082F04AtanShifted : QI := ⟨((2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789 : Rat) / (6435 * 2 ^ 520)), ((2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G006082F04AtanPositive : QI := ⟨((622995554972314248766969650762096705034912318394240537911973030648274191786587044495677545227334607944432433205930356549088398737765282339509084498185189169564752393260812401 : Rat) / (122737884521484375 * 2 ^ 520)), ((622995554972699679746211384164512422233974444616105580969884047814189777273177327742104761058775467418154892942201123864015488012641411810350226257933349529064202784651294607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS004G006082F04AtanValue : QI := ⟨((406488631883 : Rat) / 274877906944), ((812977263767 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9f5327a9bc44fe9d : q11EdgeS004G006082F04AtanSeries.lo = N3.frac (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_006db77c5a4f4a01 : q11EdgeS004G006082F04AtanSeries.hi = N3.frac (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanSeries_exact : atser q11EdgeS004G006082F04AtanRatio = q11EdgeS004G006082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082F04AtanRatio q11EdgeS004G006082F04AtanDown q11EdgeS004G006082F04AtanUp q11EdgeS004G006082F04AtanH0 q11EdgeS004G006082F04AtanP6 q11EdgeS004G006082F04AtanSeries
    q11EdgeS004G006082F04AtanDown_exact q11EdgeS004G006082F04AtanUp_exact q11EdgeS004G006082F04AtanH0_exact q11EdgeS004G006082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F04AtanDown = N3.frac (101440653797) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082F04AtanUp = N3.frac (50720326899) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G006082F04AtanH0 = N3.frac (1274605441268757863663965327813417666673013653323821029864435803581759902611324039089179945648048605131109218440004374684539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91974f857b2c7eb2
  have hBridge7 : q11EdgeS004G006082F04AtanP6 = N3.frac (1187256280129783681345515736728865681089814760889275529810434019655713184414591027220803644926044077829332290051028230608308314988241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5c48f3bf9d2fc66c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (101440653797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101440653797 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G006082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (101440653797 : Int) * (1274605441268757863663965327813417666673013653323821029864435803581759902611324039089179945648048605131109218440004374684539 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (129296809295516482880157632762932516536340722809475907423666230193868798864771758101029198075118975361733608022367732187539791787544583 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanH0) = N3.frac (129296809295516482880157632762932516536340722809475907423666230193868798864771758101029198075118975361733608022367732187539791787544583) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (101440653797 : Int) * (1187256280129783681345515736728865681089814760889275529810434019655713184414591027220803644926044077829332290051028230608308314988241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (120436053280959436647870628987928260811946508822229334869643990426206294273328944507648145621058552967847420086739542205010882492558581407001077 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanP6) = N3.frac (120436053280959436647870628987928260811946508822229334869643990426206294273328944507648145621058552967847420086739542205010882492558581407001077) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (120436053280959436647870628987928260811946508822229334869643990426206294273328944507648145621058552967847420086739542205010882492558581407001077 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (120436053280959436647870628987928260811946508822229334869643990426206294273328944507648145621058552967847420086739542205010882492558581407001077 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanP6) / (13 : Rat)) = N3.frac (120436053280959436647870628987928260811946508822229334869643990426206294273328944507648145621058552967847420086739542205010882492558581407001077) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((129296809295516482880157632762932516536340722809475907423666230193868798864771758101029198075118975361733608022367732187539791787544583 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (120436053280959436647870628987928260811946508822229334869643990426206294273328944507648145621058552967847420086739542205010882492558581407001077 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanH0) - ((q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanP6) / (13 : Rat))) = N3.frac (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((129296809295516482880157632762932516536340722809475907423666230193868798864771758101029198075118975361733608022367732187539791787544583 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (120436053280959436647870628987928260811946508822229334869643990426206294273328944507648145621058552967847420086739542205010882492558581407001077 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2032033264964862303529783238304655196282208505196669203106612482782077957290449780242461053898726679333289617237826188149245779824696559945705954554528296313019 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanH0) + ((q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanP6) / (13 : Rat))) = N3.frac (2032033264964862303529783238304655196282208505196669203106612482782077957290449780242461053898726679333289617237826188149245779824696559945705954554528296313019) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50720326899 : Int) * 1099511627776 - (101440653797 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G006082F04AtanUp - q11EdgeS004G006082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2032033264964862303529783238304655196282208505196669203106612482782077957290449780242461053898726679333289617237826188149245779824696559945705954554528296313019 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanH0) + ((q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G006082F04AtanUp - q11EdgeS004G006082F04AtanDown)) = N3.frac (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G006082F04AtanSeries.lo = N3.frac (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f5327a9bc44fe9d
  have hBridge52 : q11EdgeS004G006082F04AtanSeries.hi = N3.frac (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_006db77c5a4f4a01
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanH0) - ((q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanP6) / (13 : Rat))) = q11EdgeS004G006082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanH0) + ((q11EdgeS004G006082F04AtanDown * q11EdgeS004G006082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G006082F04AtanUp - q11EdgeS004G006082F04AtanDown)) = q11EdgeS004G006082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_53741e86ec10871b : q11EdgeS004G006082F04AtanShifted.lo = N3.frac (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_306972ab939cf980 : q11EdgeS004G006082F04AtanShifted.hi = N3.frac (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanShifted_exact : atanS q11EdgeS004G006082F04AtanReduced = q11EdgeS004G006082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082F04AtanReduced q11EdgeS004G006082F04AtanRatio q11EdgeS004G006082F04AtanIndex q11EdgeS004G006082F04AtanSeries q11EdgeS004G006082F04AtanShifted
    q11EdgeS004G006082F04AtanIndex_exact q11EdgeS004G006082F04AtanRatio_exact q11EdgeS004G006082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F04AtanSeries.lo = N3.frac (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f5327a9bc44fe9d
  have hBridge5 : q11EdgeS004G006082F04AtanSeries.hi = N3.frac (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_006db77c5a4f4a01
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G006082F04AtanSeries.lo) = N3.frac (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G006082F04AtanSeries.hi) = N3.frac (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G006082F04AtanShifted.lo = N3.frac (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53741e86ec10871b
  have hBridge17 : q11EdgeS004G006082F04AtanShifted.hi = N3.frac (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_306972ab939cf980
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G006082F04AtanSeries.lo) = q11EdgeS004G006082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G006082F04AtanSeries.hi) = q11EdgeS004G006082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G006082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2e3d5e329ab4d384 : q11EdgeS004G006082F04AtanPositive.lo = N3.frac (622995554972314248766969650762096705034912318394240537911973030648274191786587044495677545227334607944432433205930356549088398737765282339509084498185189169564752393260812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8b66de7c8ffda0c : q11EdgeS004G006082F04AtanPositive.hi = N3.frac (622995554972699679746211384164512422233974444616105580969884047814189777273177327742104761058775467418154892942201123864015488012641411810350226257933349529064202784651294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F04AtanPositive_exact : atanP q11EdgeS004G006082F04AtanMagnitude = q11EdgeS004G006082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082F04AtanMagnitude q11EdgeS004G006082F04AtanReduced q11EdgeS004G006082F04AtanShifted q11EdgeS004G006082F04AtanPositive
    q11EdgeS004G006082F04AtanReduced_exact q11EdgeS004G006082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F04AtanMagnitude = N3.frac (9100813999713482446661) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (1 : Int) * 839638707675000000000 < (9100813999713482446661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8261175292038482446660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082F04AtanShifted.lo = N3.frac (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53741e86ec10871b
  have hBridge24 : q11EdgeS004G006082F04AtanShifted.hi = N3.frac (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_306972ab939cf980
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2032033264984950755451066648313595774455927530374161432154661572137856632325639047381766245664200849106503188072239674451012031443028767669202174670474273595579 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (622995554972314248766969650762096705034912318394240537911973030648274191786587044495677545227334607944432433205930356549088398737765282339509084498185189169564752393260812401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082F04AtanShifted.hi) = N3.frac (622995554972314248766969650762096705034912318394240537911973030648274191786587044495677545227334607944432433205930356549088398737765282339509084498185189169564752393260812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2032033264964743071837035088462373804359510456218465376062878475740557009739927836011130458243664107669124769270388019203359907677913599172038321558935365246789 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (622995554972699679746211384164512422233974444616105580969884047814189777273177327742104761058775467418154892942201123864015488012641411810350226257933349529064202784651294607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082F04AtanShifted.lo) = N3.frac (622995554972699679746211384164512422233974444616105580969884047814189777273177327742104761058775467418154892942201123864015488012641411810350226257933349529064202784651294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082F04AtanPositive.lo = N3.frac (622995554972314248766969650762096705034912318394240537911973030648274191786587044495677545227334607944432433205930356549088398737765282339509084498185189169564752393260812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e3d5e329ab4d384
  have hBridge46 : q11EdgeS004G006082F04AtanPositive.hi = N3.frac (622995554972699679746211384164512422233974444616105580969884047814189777273177327742104761058775467418154892942201123864015488012641411810350226257933349529064202784651294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8b66de7c8ffda0c
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (622995554972314248766969650762096705034912318394240537911973030648274191786587044495677545227334607944432433205930356549088398737765282339509084498185189169564752393260812401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (622995554972314248766969650762096705034912318394240537911973030648274191786587044495677545227334607944432433205930356549088398737765282339509084498185189169564752393260812401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082F04AtanShifted.hi) = q11EdgeS004G006082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (622995554972699679746211384164512422233974444616105580969884047814189777273177327742104761058775467418154892942201123864015488012641411810350226257933349529064202784651294607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (622995554972699679746211384164512422233974444616105580969884047814189777273177327742104761058775467418154892942201123864015488012641411810350226257933349529064202784651294607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082F04AtanShifted.lo) = q11EdgeS004G006082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082F04AtanValue_exact : atanI q11EdgeS004G006082F04AtanArgument = q11EdgeS004G006082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082F04AtanArgument q11EdgeS004G006082F04AtanMagnitude q11EdgeS004G006082F04AtanPositive q11EdgeS004G006082F04AtanValue
    q11EdgeS004G006082F04AtanMagnitude_exact q11EdgeS004G006082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F04AtanArgument = N3.frac (9100813999713482446661) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (0 : Int) * 839638707675000000000 ≤ (9100813999713482446661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9100813999713482446661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082F04AtanPositive.lo = N3.frac (622995554972314248766969650762096705034912318394240537911973030648274191786587044495677545227334607944432433205930356549088398737765282339509084498185189169564752393260812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e3d5e329ab4d384
  have hBridge10 : q11EdgeS004G006082F04AtanPositive.hi = N3.frac (622995554972699679746211384164512422233974444616105580969884047814189777273177327742104761058775467418154892942201123864015488012641411810350226257933349529064202784651294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8b66de7c8ffda0c
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1625954527532 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (622995554972314248766969650762096705034912318394240537911973030648274191786587044495677545227334607944432433205930356549088398737765282339509084498185189169564752393260812401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 268534223405176493201670320064744363514136714517640557627642911744244520976766093952623052800163115429409068215081702350296153552860220229714339249132462948587535535676850176 rfl
  have hInt13 : (622995554972314248766969650762096705034912318394240537911973030648274191786587044495677545227334607944432433205930356549088398737765282339509084498185189169564752393260812401 : Int) * 1099511627776 < ((1625954527532 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 152751147831056965469027193916967647376145116808101880778856687329727898620515521260853808082180749595910048032135278788590107364595229856249042251620228251412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS004G006082F04AtanPositive.lo) = N3.frac (1625954527532) 1099511627776 := root129_rdn_cert (1625954527532 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1625954527534 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (622995554972699679746211384164512422233974444616105580969884047814189777273177327742104761058775467418154892942201123864015488012641411810350226257933349529064202784651294607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 271034695550318994012908874270310175378261298387969237480866976439235453643574293874362831346871653081780990287885472588134507886474074314819870443097816163696921888300204031 rfl
  have hInt17 : (622995554972699679746211384164512422233974444616105580969884047814189777273177327742104761058775467418154892942201123864015488012641411810350226257933349529064202784651294607 : Int) * 1099511627776 ≤ (1625954527534 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 150250675685914464657788639711401835512020532937773200925632622634736965953707321339114029535472211943538125959331508550751753030981375771143511057654875036303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS004G006082F04AtanPositive.hi) = N3.frac (1625954527534) 1099511627776 := root129_rup_cert (1625954527534 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082F04AtanValue.lo = N3.frac (406488631883) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G006082F04AtanValue.hi = N3.frac (812977263767) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1625954527532 : Int) * 274877906944 = (406488631883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082F04AtanPositive.lo) = q11EdgeS004G006082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1625954527534 : Int) * 549755813888 = (812977263767 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082F04AtanPositive.hi) = q11EdgeS004G006082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082F04 : EV := ⟨⟨((7690538601205 : Rat) / 1099511627776), ((120164665669 : Rat) / 17179869184)⟩, ⟨((4193364412539 : Rat) / 2199023255552), ((4193364413019 : Rat) / 2199023255552)⟩, ⟨((406488631883 : Rat) / 274877906944), ((812977263767 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G006082F04AtU_exact : edge q11EdgeS004G006082F04U q11EdgeS004G006082Y = q11EdgeS004G006082F04 := by
  refine q11Edge082_exact q11EdgeS004G006082F04U q11EdgeS004G006082Y q11EdgeS004G006082F04LogArgument q11EdgeS004G006082F04AtanArgument q11EdgeS004G006082F04LogValue q11EdgeS004G006082F04AtanValue q11EdgeS004G006082F04
    q11EdgeS004G006082F04LogArgument_exact q11EdgeS004G006082F04AtanArgument_exact q11EdgeS004G006082F04LogValue_exact q11EdgeS004G006082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F04U = N3.frac (9100813999713482446661) (1357548392963695445000) := rfl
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
  have hInt18 : (0 : Int) * 1357548392963695445000 ≤ (9100813999713482446661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9100813999713482446661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082F04LogValue.lo = N3.frac (4193364412539) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G006082F04LogValue.hi = N3.frac (4193364413019) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4193364412539 : Int) * (2199023255552 : Int) = (4193364412539 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.lo) = N3.frac (4193364412539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4193364413019 : Int) * (2199023255552 : Int) = (4193364413019 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.hi) = N3.frac (4193364413019) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082F04AtanValue.lo = N3.frac (406488631883) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G006082F04AtanValue.hi = N3.frac (812977263767) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4193364412539 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1994341156987 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.lo) - (1 : Rat)) = N3.frac (1994341156987) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9100813999713482446661 : Int) * (1994341156987 : Int) * (2985280486664411367208533360640000 : Int) = (18150127921712073669176814254970407 : Int) * 1357548392963695445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.lo) - (1 : Rat))) = N3.frac (18150127921712073669176814254970407) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1166125190103285690315833344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (406488631883 : Int) * (1166125190103285690315833344 : Int) = (1066573717371315380631328125 : Int) * 271509678592739089 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082F04AtanValue.lo) = N3.frac (1066573717371315380631328125) (1166125190103285690315833344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1166125190103285690315833344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((18150127921712073669176814254970407 : Int) * 1166125190103285690315833344 + (1066573717371315380631328125 : Int) * 2985280486664411367208533360640000) * (2985280486664411367208533360640000 : Int) = (20880556638182641043593014254970407 : Int) * 2985280486664411367208533360640000 * 1166125190103285690315833344 := rfl
  have hBridge57 : ((q11EdgeS004G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F04AtanValue.lo)) = N3.frac (20880556638182641043593014254970407) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4193364413019 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1994341157467 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.hi) - (1 : Rat)) = N3.frac (1994341157467) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9100813999713482446661 : Int) * (1994341157467 : Int) * (2985280486664411367208533360640000 : Int) = (18150127926080464389039285829367687 : Int) * 1357548392963695445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.hi) - (1 : Rat))) = N3.frac (18150127926080464389039285829367687) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (812977263767 : Int) * (2332250380206571380631666688 : Int) = (2133147434745254632224140625 : Int) * 271509678592739089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082F04AtanValue.hi) = N3.frac (2133147434745254632224140625) (2332250380206571380631666688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((18150127926080464389039285829367687 : Int) * 2332250380206571380631666688 + (2133147434745254632224140625 : Int) * 2985280486664411367208533360640000) * (2985280486664411367208533360640000 : Int) = (20880556642554390318286185829367687 : Int) * 2985280486664411367208533360640000 * 2332250380206571380631666688 := rfl
  have hBridge77 : ((q11EdgeS004G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F04AtanValue.hi)) = N3.frac (20880556642554390318286185829367687) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2985280486664411367208533360640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7690538601205 : Int) * 2985280486664411367208533360640000 ≤ (20880556638182641043593014254970407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454076001046722268960695708024832 rfl
  have hInt80 : (20880556638182641043593014254970407 : Int) * 1099511627776 < ((7690538601205 : Int)+1) * 2985280486664411367208533360640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2531204485617689098247837652615167 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F04AtanValue.lo))) = N3.frac (7690538601205) 1099511627776 := root129_rdn_cert (7690538601205 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2985280486664411367208533360640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7690538602816 : Int)-1) * 2985280486664411367208533360640000 < (20880556642554390318286185829367687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 941653717780861780828003984474111 rfl
  have hInt84 : (20880556642554390318286185829367687 : Int) * 1099511627776 ≤ (7690538602816 : Int) * 2985280486664411367208533360640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2043626768883549586380529376165888 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F04AtanValue.hi))) = N3.frac (7690538602816) 1099511627776 := root129_rup_cert (7690538602816 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082F04.g.lo = N3.frac (7690538601205) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7690538601205 : Int) * 1099511627776 = (7690538601205 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F04AtanValue.lo))) = q11EdgeS004G006082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082F04.g.hi = N3.frac (120164665669) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7690538602816 : Int) * 17179869184 = (120164665669 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F04AtanValue.hi))) = q11EdgeS004G006082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082F04.l.lo = N3.frac (4193364412539) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4193364412539 : Int) * 2199023255552 = (4193364412539 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.lo) = q11EdgeS004G006082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082F04.l.hi = N3.frac (4193364413019) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4193364413019 : Int) * 2199023255552 = (4193364413019 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F04LogValue.hi) = q11EdgeS004G006082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082F04.a.lo = N3.frac (406488631883) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (406488631883 : Int) * 274877906944 = (406488631883 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G006082F04AtanValue.lo = q11EdgeS004G006082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082F04.a.hi = N3.frac (812977263767) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (812977263767 : Int) * 549755813888 = (812977263767 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G006082F04AtanValue.hi = q11EdgeS004G006082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082F04_exact : edge (q11EdgeS004G006082X + frequencyEdge 4) q11EdgeS004G006082Y = q11EdgeS004G006082F04 := by
  rw [q11EdgeS004G006082F04U_exact]
  exact q11EdgeS004G006082F04AtU_exact

end Li2Lean.P0.Q11Data
end
