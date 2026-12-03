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
def q11EdgeS004G006082F00U : Rat := ((3670620427858700666661 : Rat) / 1357548392963695445000)
def q11EdgeS004G006082F00LogArgument : Rat := ((14178447484839734849091760803418045836888921 : Rat) / 1842937639238312068403657790713748025000000)
def q11EdgeS004G006082F00AtanArgument : Rat := ((1223540142619566888887 : Rat) / 279879569225000000000)
theorem q11EdgeS004G006082F00U_exact : q11EdgeS004G006082X + frequencyEdge 0 = q11EdgeS004G006082F00U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 2 + (1 : Int) * 1357548392963695445000) * (1357548392963695445000 : Int) = (3670620427858700666661 : Int) * 1357548392963695445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G006082X + frequencyEdge 0) = N3.frac (3670620427858700666661) (1357548392963695445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082F00U = N3.frac (3670620427858700666661) (1357548392963695445000) := rfl
  have hInt9 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3670620427858700666661 : Int) * 1357548392963695445000 = (3670620427858700666661 : Int) * 1357548392963695445000 := rfl
  have hBridge12 : (q11EdgeS004G006082X + frequencyEdge 0) = q11EdgeS004G006082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082F00LogArgument_exact : q11EdgeS004G006082F00U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082F00LogArgument := by
  have hBridge1 : q11EdgeS004G006082F00U = N3.frac (3670620427858700666661) (1357548392963695445000) := rfl
  have hInt2 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3670620427858700666661 : Int) * (3670620427858700666661 : Int) * (1842937639238312068403657790713748025000000 : Int) = (13473454325413590745186135803418045836888921 : Int) * 1357548392963695445000 * 1357548392963695445000 := rfl
  have hBridge6 : (q11EdgeS004G006082F00U * q11EdgeS004G006082F00U) = N3.frac (13473454325413590745186135803418045836888921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00U ^ 2) = (q11EdgeS004G006082F00U * q11EdgeS004G006082F00U) := pow_two q11EdgeS004G006082F00U
  have hBridge8 : (q11EdgeS004G006082F00U ^ 2) = N3.frac (13473454325413590745186135803418045836888921) (1842937639238312068403657790713748025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13473454325413590745186135803418045836888921 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 1842937639238312068403657790713748025000000) * (1842937639238312068403657790713748025000000 : Int) = (14178447484839734849091760803418045836888921 : Int) * 1842937639238312068403657790713748025000000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082F00U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (14178447484839734849091760803418045836888921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082F00LogArgument = N3.frac (14178447484839734849091760803418045836888921) (1842937639238312068403657790713748025000000) := rfl
  have hInt23 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14178447484839734849091760803418045836888921 : Int) * 1842937639238312068403657790713748025000000 = (14178447484839734849091760803418045836888921 : Int) * 1842937639238312068403657790713748025000000 := rfl
  have hBridge26 : ((q11EdgeS004G006082F00U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082F00AtanArgument_exact : q11EdgeS004G006082F00U / q11EdgeS004G006082Y = q11EdgeS004G006082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G006082F00U = N3.frac (3670620427858700666661) (1357548392963695445000) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3670620427858700666661 : Int) * 271509678592739089 * (279879569225000000000 : Int) = (1223540142619566888887 : Int) * 1357548392963695445000 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082F00U / q11EdgeS004G006082Y) = N3.frac (1223540142619566888887) (279879569225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082F00AtanArgument = N3.frac (1223540142619566888887) (279879569225000000000) := rfl
  have hInt10 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223540142619566888887 : Int) * 279879569225000000000 = (1223540142619566888887 : Int) * 279879569225000000000 := rfl
  have hBridge13 : (q11EdgeS004G006082F00U / q11EdgeS004G006082Y) = q11EdgeS004G006082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082F00LogK : Int := 3
def q11EdgeS004G006082F00LogDown : Rat := ((1057372177269 : Rat) / 1099511627776)
def q11EdgeS004G006082F00LogUp : Rat := ((528686088635 : Rat) / 549755813888)
def q11EdgeS004G006082F00LogY : Rat := ((-42139450507 : Rat) / 2156883805045)
theorem q11EdgeS004G006082F00LogK_exact : logRed q11EdgeS004G006082F00LogArgument = q11EdgeS004G006082F00LogK := by
  have hBridge1 : q11EdgeS004G006082F00LogArgument = N3.frac (14178447484839734849091760803418045836888921) (1842937639238312068403657790713748025000000) := rfl
  have hInt2 : (1842937639238312068403657790713748025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (104306645826163384628636075494140763349481 : Int) * 14178447484839734849091760803418045836888921 + (-802472242510207068218536373681761574495540 : Int) * 1842937639238312068403657790713748025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082F00LogArgument.num = (14178447484839734849091760803418045836888921 : Int) ∧ q11EdgeS004G006082F00LogArgument.den = (1842937639238312068403657790713748025000000 : Nat) := N3.canonical hInt2 (104306645826163384628636075494140763349481) (-802472242510207068218536373681761574495540) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14178447484839734849091760803418045836888921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14178447484839734849091760803418045836888921 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14178447484839734849091760803418045836888921 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1842937639238312068403657790713748025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1842937639238312068403657790713748025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1842937639238312068403657790713748025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14743501113906496547229262325709984200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14178447484839734849091760803418045836888921 : Int) * 1 * (14743501113906496547229262325709984200000000 : Int) = (14178447484839734849091760803418045836888921 : Int) * 1842937639238312068403657790713748025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082F00LogArgument / pow2z (3 : Int)) = N3.frac (14178447484839734849091760803418045836888921) (14743501113906496547229262325709984200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (14743501113906496547229262325709984200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14743501113906496547229262325709984199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14178447484839734849091760803418045836888921 : Int) * 3 ≤ (4 : Int) * 14743501113906496547229262325709984200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16438662001106781641641766892585799289333237 rfl
  have hBridge42 : (q11EdgeS004G006082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (14743501113906496547229262325709984200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14743501113906496547229262325709984199999999 rfl
  have hInt45 : (2 : Int) * 14743501113906496547229262325709984200000000 ≤ (14178447484839734849091760803418045836888921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13048340226706211452816757758834169110666763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G006082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G006082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14178447484839734849091760803418045836888921 : Int) - (Nat.log2 1842937639238312068403657790713748025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G006082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G006082F00LogDown_exact : rdn (q11EdgeS004G006082F00LogArgument / pow2z q11EdgeS004G006082F00LogK) = q11EdgeS004G006082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G006082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G006082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F00LogArgument = N3.frac (14178447484839734849091760803418045836888921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14743501113906496547229262325709984200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14178447484839734849091760803418045836888921 : Int) * 1 * (14743501113906496547229262325709984200000000 : Int) = (14178447484839734849091760803418045836888921 : Int) * 1842937639238312068403657790713748025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F00LogArgument / pow2z q11EdgeS004G006082F00LogK) = N3.frac (14178447484839734849091760803418045836888921) (14743501113906496547229262325709984200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14743501113906496547229262325709984200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1057372177269 : Int) * 14743501113906496547229262325709984200000000 ≤ (14178447484839734849091760803418045836888921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13430918181479641511488492925128566610269696 rfl
  have hInt18 : (14178447484839734849091760803418045836888921 : Int) * 1099511627776 < ((1057372177269 : Int)+1) * 14743501113906496547229262325709984200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1312582932426855035740769400581417589730303 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082F00LogArgument / pow2z q11EdgeS004G006082F00LogK)) = N3.frac (1057372177269) 1099511627776 := root129_rdn_cert (1057372177269 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082F00LogDown = N3.frac (1057372177269) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1057372177269 : Int) * 1099511627776 = (1057372177269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082F00LogArgument / pow2z q11EdgeS004G006082F00LogK)) = q11EdgeS004G006082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082F00LogUp_exact : rup (q11EdgeS004G006082F00LogArgument / pow2z q11EdgeS004G006082F00LogK) = q11EdgeS004G006082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G006082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G006082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F00LogArgument = N3.frac (14178447484839734849091760803418045836888921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14743501113906496547229262325709984200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14178447484839734849091760803418045836888921 : Int) * 1 * (14743501113906496547229262325709984200000000 : Int) = (14178447484839734849091760803418045836888921 : Int) * 1842937639238312068403657790713748025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F00LogArgument / pow2z q11EdgeS004G006082F00LogK) = N3.frac (14178447484839734849091760803418045836888921) (14743501113906496547229262325709984200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14743501113906496547229262325709984200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1057372177270 : Int)-1) * 14743501113906496547229262325709984200000000 < (14178447484839734849091760803418045836888921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13430918181479641511488492925128566610269695 rfl
  have hInt18 : (14178447484839734849091760803418045836888921 : Int) * 1099511627776 ≤ (1057372177270 : Int) * 14743501113906496547229262325709984200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1312582932426855035740769400581417589730304 rfl
  have hBridge19 : (rup (q11EdgeS004G006082F00LogArgument / pow2z q11EdgeS004G006082F00LogK)) = N3.frac (1057372177270) 1099511627776 := root129_rup_cert (1057372177270 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082F00LogUp = N3.frac (528686088635) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1057372177270 : Int) * 549755813888 = (528686088635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082F00LogArgument / pow2z q11EdgeS004G006082F00LogK)) = q11EdgeS004G006082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082F00LogY_exact : logCoordinate q11EdgeS004G006082F00LogDown = q11EdgeS004G006082F00LogY := by
  have hBridge1 : q11EdgeS004G006082F00LogDown = N3.frac (1057372177269) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1057372177269 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-42139450507 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082F00LogDown - (1 : Rat)) = N3.frac (-42139450507) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1057372177269 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2156883805045 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082F00LogDown + (1 : Rat)) = N3.frac (2156883805045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-42139450507 : Int) * 1099511627776 * (2156883805045 : Int) = (-42139450507 : Int) * 1099511627776 * (2156883805045 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082F00LogDown - (1 : Rat)) / (q11EdgeS004G006082F00LogDown + (1 : Rat))) = N3.frac (-42139450507) (2156883805045) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082F00LogDown = ((q11EdgeS004G006082F00LogDown - (1 : Rat)) / (q11EdgeS004G006082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082F00LogDown = N3.frac (-42139450507) (2156883805045) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt23 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-42139450507 : Int) * 2156883805045 = (-42139450507 : Int) * 2156883805045 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082F00LogDown = q11EdgeS004G006082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082F00LogH0 : Rat := ((19613959362821021399250392242987873878594713865655896758532670421162093541812638789109502563545876700155409347950372614114956 : Rat) / 19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625)
def q11EdgeS004G006082F00LogH1 : Rat := ((1405512555475157896288552331438400953080179527568726130210962729621898941526057023998019326019039619 : Rat) / 4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625)
def q11EdgeS004G006082F00LogH2 : Rat := ((181280641484788483996715578594114039788051737992684922719165978117523177056 : Rat) / 906156075891363987172200331408798413334100829317863660260457224927952640625)
def q11EdgeS004G006082F00LogH3 : Rat := ((194840152936722940960806923279676516149380391295133 : Rat) / 1363476156433755083679319119860288716057992625839375)
def q11EdgeS004G006082F00LogH4 : Rat := ((4653600621156423669544156 : Rat) / 41869329736188578107068225)
def q11EdgeS004G006082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082F00LogP1 : Rat := ((1775733289031902557049 : Rat) / 4652147748465397567452025)
def q11EdgeS004G006082F00LogP2 : Rat := ((3153228713776058386113279581468264699588401 : Rat) / 21642478673551667994909827299369662159650676600625)
def q11EdgeS004G006082F00LogP3 : Rat := ((5599293194983395826358751472650518895346986411742540809721188649 : Rat) / 100684008432373776352466703489866490370455647701984851140050802769772515625)
def q11EdgeS004G006082F00LogP4 : Rat := ((9942851321381815541715933912421458032387796919460149907913773704360577435658813736801 : Rat) / 468396883135138766558129557346050028505996962608916087792920679654915893239169016537350905750390625)
def q11EdgeS004G006082F00LogP5 : Rat := ((17655852079272529718192660433841581047020790481867051081327276399165233073937850580395707500626958773260249 : Rat) / 2179051505265345762524104146562359057822586747582229077989809026988525368581987792199766140112141247075836649346429697265625)
def q11EdgeS004G006082F00LogP6 : Rat := ((31352084283387364752044193197598866860250008063326611397213130802857196754799399736835312514791790884042295965260267149446445201 : Rat) / 10137269554010313701471019265107586399386440217440205993073873751763706986223004929725957553096096141388035986506489476279314684227288311640869140625)
theorem q11EdgeS004G006082F00LogH6_exact : hsum (q11EdgeS004G006082F00LogY ^ 2) 6 0 = q11EdgeS004G006082F00LogH6 := by
  have hBridge1 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt2 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge6 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge8 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082F00LogH5_exact : hsum (q11EdgeS004G006082F00LogY ^ 2) 5 1 = q11EdgeS004G006082F00LogH5 := by
  have hBridge1 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt2 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge6 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge8 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1775733289031902557049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4652147748465397567452025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH6)) = q11EdgeS004G006082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F00LogY ^ 2) 5 0 q11EdgeS004G006082F00LogH6 q11EdgeS004G006082F00LogH5 q11EdgeS004G006082F00LogH6_exact hBridge32
theorem q11EdgeS004G006082F00LogH4_exact : hsum (q11EdgeS004G006082F00LogY ^ 2) 4 2 = q11EdgeS004G006082F00LogH4 := by
  have hBridge1 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt2 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge6 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge8 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F00LogH4 = N3.frac (4653600621156423669544156) (41869329736188578107068225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1775733289031902557049 : Int) * (1 : Int) * (4652147748465397567452025 : Int) = (161430299002900232459 : Int) * 4652147748465397567452025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH5) = N3.frac (161430299002900232459) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41869329736188578107068225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4652147748465397567452025 + (161430299002900232459 : Int) * 9) * (41869329736188578107068225 : Int) = (4653600621156423669544156 : Int) * 9 * 4652147748465397567452025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH5)) = N3.frac (4653600621156423669544156) (41869329736188578107068225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41869329736188578107068225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41869329736188578107068225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4653600621156423669544156 : Int) * 41869329736188578107068225 = (4653600621156423669544156 : Int) * 41869329736188578107068225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH5)) = q11EdgeS004G006082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F00LogY ^ 2) 4 1 q11EdgeS004G006082F00LogH5 q11EdgeS004G006082F00LogH4 q11EdgeS004G006082F00LogH5_exact hBridge32
theorem q11EdgeS004G006082F00LogH3_exact : hsum (q11EdgeS004G006082F00LogY ^ 2) 3 3 = q11EdgeS004G006082F00LogH3 := by
  have hBridge1 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt2 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge6 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge8 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F00LogH3 = N3.frac (194840152936722940960806923279676516149380391295133) (1363476156433755083679319119860288716057992625839375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F00LogH4 = N3.frac (4653600621156423669544156) (41869329736188578107068225) := rfl
  have hInt19 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41869329736188578107068225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194782308061965011954188445694326959436856089405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1775733289031902557049 : Int) * (4653600621156423669544156 : Int) * (194782308061965011954188445694326959436856089405625 : Int) = (8263553536847000945496797907079530360614555644 : Int) * 4652147748465397567452025 * 41869329736188578107068225 := rfl
  have hBridge23 : ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH4) = N3.frac (8263553536847000945496797907079530360614555644) (194782308061965011954188445694326959436856089405625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194782308061965011954188445694326959436856089405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1363476156433755083679319119860288716057992625839375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 194782308061965011954188445694326959436856089405625 + (8263553536847000945496797907079530360614555644 : Int) * 7) * (1363476156433755083679319119860288716057992625839375 : Int) = (194840152936722940960806923279676516149380391295133 : Int) * 7 * 194782308061965011954188445694326959436856089405625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH4)) = N3.frac (194840152936722940960806923279676516149380391295133) (1363476156433755083679319119860288716057992625839375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1363476156433755083679319119860288716057992625839375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1363476156433755083679319119860288716057992625839375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (194840152936722940960806923279676516149380391295133 : Int) * 1363476156433755083679319119860288716057992625839375 = (194840152936722940960806923279676516149380391295133 : Int) * 1363476156433755083679319119860288716057992625839375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH4)) = q11EdgeS004G006082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F00LogY ^ 2) 3 2 q11EdgeS004G006082F00LogH4 q11EdgeS004G006082F00LogH3 q11EdgeS004G006082F00LogH4_exact hBridge32
theorem q11EdgeS004G006082F00LogH2_exact : hsum (q11EdgeS004G006082F00LogY ^ 2) 2 4 = q11EdgeS004G006082F00LogH2 := by
  have hBridge1 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt2 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge6 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge8 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F00LogH2 = N3.frac (181280641484788483996715578594114039788051737992684922719165978117523177056) (906156075891363987172200331408798413334100829317863660260457224927952640625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F00LogH3 = N3.frac (194840152936722940960806923279676516149380391295133) (1363476156433755083679319119860288716057992625839375) := rfl
  have hInt19 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1363476156433755083679319119860288716057992625839375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (906156075891363987172200331408798413334100829317863660260457224927952640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1775733289031902557049 : Int) * (194840152936722940960806923279676516149380391295133 : Int) * (906156075891363987172200331408798413334100829317863660260457224927952640625 : Int) = (49426306515686562275512312354357121231572129112190667074533131932648931 : Int) * 4652147748465397567452025 * 1363476156433755083679319119860288716057992625839375 := rfl
  have hBridge23 : ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH3) = N3.frac (49426306515686562275512312354357121231572129112190667074533131932648931) (906156075891363987172200331408798413334100829317863660260457224927952640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (906156075891363987172200331408798413334100829317863660260457224927952640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (906156075891363987172200331408798413334100829317863660260457224927952640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 906156075891363987172200331408798413334100829317863660260457224927952640625 + (49426306515686562275512312354357121231572129112190667074533131932648931 : Int) * 5) * (906156075891363987172200331408798413334100829317863660260457224927952640625 : Int) = (181280641484788483996715578594114039788051737992684922719165978117523177056 : Int) * 5 * 906156075891363987172200331408798413334100829317863660260457224927952640625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH3)) = N3.frac (181280641484788483996715578594114039788051737992684922719165978117523177056) (906156075891363987172200331408798413334100829317863660260457224927952640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (906156075891363987172200331408798413334100829317863660260457224927952640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (906156075891363987172200331408798413334100829317863660260457224927952640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181280641484788483996715578594114039788051737992684922719165978117523177056 : Int) * 906156075891363987172200331408798413334100829317863660260457224927952640625 = (181280641484788483996715578594114039788051737992684922719165978117523177056 : Int) * 906156075891363987172200331408798413334100829317863660260457224927952640625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH3)) = q11EdgeS004G006082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F00LogY ^ 2) 2 3 q11EdgeS004G006082F00LogH3 q11EdgeS004G006082F00LogH2 q11EdgeS004G006082F00LogH3_exact hBridge32
theorem q11EdgeS004G006082F00LogH1_exact : hsum (q11EdgeS004G006082F00LogY ^ 2) 1 5 = q11EdgeS004G006082F00LogH1 := by
  have hBridge1 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt2 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge6 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge8 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F00LogH1 = N3.frac (1405512555475157896288552331438400953080179527568726130210962729621898941526057023998019326019039619) (4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F00LogH2 = N3.frac (181280641484788483996715578594114039788051737992684922719165978117523177056) (906156075891363987172200331408798413334100829317863660260457224927952640625) := rfl
  have hInt19 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (906156075891363987172200331408798413334100829317863660260457224927952640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1775733289031902557049 : Int) * (181280641484788483996715578594114039788051737992684922719165978117523177056 : Int) * (4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625 : Int) = (321906069741596614163659400250867562188639741977866832200690657151261808549974385966608767867744 : Int) * 4652147748465397567452025 * 906156075891363987172200331408798413334100829317863660260457224927952640625 := rfl
  have hBridge23 : ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH2) = N3.frac (321906069741596614163659400250867562188639741977866832200690657151261808549974385966608767867744) (4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625 + (321906069741596614163659400250867562188639741977866832200690657151261808549974385966608767867744 : Int) * 3) * (4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625 : Int) = (1405512555475157896288552331438400953080179527568726130210962729621898941526057023998019326019039619 : Int) * 3 * 4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH2)) = N3.frac (1405512555475157896288552331438400953080179527568726130210962729621898941526057023998019326019039619) (4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1405512555475157896288552331438400953080179527568726130210962729621898941526057023998019326019039619 : Int) * 4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625 = (1405512555475157896288552331438400953080179527568726130210962729621898941526057023998019326019039619 : Int) * 4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH2)) = q11EdgeS004G006082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F00LogY ^ 2) 1 4 q11EdgeS004G006082F00LogH2 q11EdgeS004G006082F00LogH1 q11EdgeS004G006082F00LogH2_exact hBridge32
theorem q11EdgeS004G006082F00LogH0_exact : hsum (q11EdgeS004G006082F00LogY ^ 2) 0 6 = q11EdgeS004G006082F00LogH0 := by
  have hBridge1 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt2 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge6 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge8 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F00LogH0 = N3.frac (19613959362821021399250392242987873878594713865655896758532670421162093541812638789109502563545876700155409347950372614114956) (19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F00LogH1 = N3.frac (1405512555475157896288552331438400953080179527568726130210962729621898941526057023998019326019039619) (4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625) := rfl
  have hInt19 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1775733289031902557049 : Int) * (1405512555475157896288552331438400953080179527568726130210962729621898941526057023998019326019039619 : Int) * (19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625 : Int) = (2495815432909536533454923926642358191433137415835056624389178265365224574748659311607302536605476472879503832505338724331 : Int) * 4652147748465397567452025 * 4215571948216248899023166016114450256553972663480244790136286116894243039152521148836158151753515625 := rfl
  have hBridge23 : ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH1) = N3.frac (2495815432909536533454923926642358191433137415835056624389178265365224574748659311607302536605476472879503832505338724331) (19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625 + (2495815432909536533454923926642358191433137415835056624389178265365224574748659311607302536605476472879503832505338724331 : Int) * 1) * (19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625 : Int) = (19613959362821021399250392242987873878594713865655896758532670421162093541812638789109502563545876700155409347950372614114956 : Int) * 1 * 19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH1)) = N3.frac (19613959362821021399250392242987873878594713865655896758532670421162093541812638789109502563545876700155409347950372614114956) (19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19613959362821021399250392242987873878594713865655896758532670421162093541812638789109502563545876700155409347950372614114956 : Int) * 19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625 = (19613959362821021399250392242987873878594713865655896758532670421162093541812638789109502563545876700155409347950372614114956 : Int) * 19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082F00LogY ^ 2) * q11EdgeS004G006082F00LogH1)) = q11EdgeS004G006082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F00LogY ^ 2) 0 5 q11EdgeS004G006082F00LogH1 q11EdgeS004G006082F00LogH0 q11EdgeS004G006082F00LogH1_exact hBridge32
theorem q11EdgeS004G006082F00LogP0_exact : (q11EdgeS004G006082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082F00LogP0 := by
  have hBridge1 : q11EdgeS004G006082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082F00LogP1_exact : (q11EdgeS004G006082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082F00LogP1 := by
  have hBridge1 : q11EdgeS004G006082F00LogP1 = N3.frac (1775733289031902557049) (4652147748465397567452025) := rfl
  have hBridge2 : q11EdgeS004G006082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt4 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge8 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge10 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1775733289031902557049 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 1 * 4652147748465397567452025 := rfl
  have hBridge15 : (q11EdgeS004G006082F00LogP0 * (q11EdgeS004G006082F00LogY ^ 2)) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1775733289031902557049 : Int) * 4652147748465397567452025 = (1775733289031902557049 : Int) * 4652147748465397567452025 := rfl
  have hBridge19 : (q11EdgeS004G006082F00LogP0 * (q11EdgeS004G006082F00LogY ^ 2)) = q11EdgeS004G006082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F00LogY ^ 2) 0 q11EdgeS004G006082F00LogP0 q11EdgeS004G006082F00LogP1 q11EdgeS004G006082F00LogP0_exact hBridge19
theorem q11EdgeS004G006082F00LogP2_exact : (q11EdgeS004G006082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082F00LogP2 := by
  have hBridge1 : q11EdgeS004G006082F00LogP2 = N3.frac (3153228713776058386113279581468264699588401) (21642478673551667994909827299369662159650676600625) := rfl
  have hBridge2 : q11EdgeS004G006082F00LogP1 = N3.frac (1775733289031902557049) (4652147748465397567452025) := rfl
  have hBridge3 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt4 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge8 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge10 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge9.trans hBridge8
  have hInt11 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21642478673551667994909827299369662159650676600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1775733289031902557049 : Int) * (1775733289031902557049 : Int) * (21642478673551667994909827299369662159650676600625 : Int) = (3153228713776058386113279581468264699588401 : Int) * 4652147748465397567452025 * 4652147748465397567452025 := rfl
  have hBridge15 : (q11EdgeS004G006082F00LogP1 * (q11EdgeS004G006082F00LogY ^ 2)) = N3.frac (3153228713776058386113279581468264699588401) (21642478673551667994909827299369662159650676600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21642478673551667994909827299369662159650676600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21642478673551667994909827299369662159650676600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3153228713776058386113279581468264699588401 : Int) * 21642478673551667994909827299369662159650676600625 = (3153228713776058386113279581468264699588401 : Int) * 21642478673551667994909827299369662159650676600625 := rfl
  have hBridge19 : (q11EdgeS004G006082F00LogP1 * (q11EdgeS004G006082F00LogY ^ 2)) = q11EdgeS004G006082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F00LogY ^ 2) 1 q11EdgeS004G006082F00LogP1 q11EdgeS004G006082F00LogP2 q11EdgeS004G006082F00LogP1_exact hBridge19
theorem q11EdgeS004G006082F00LogP3_exact : (q11EdgeS004G006082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082F00LogP3 := by
  have hBridge1 : q11EdgeS004G006082F00LogP3 = N3.frac (5599293194983395826358751472650518895346986411742540809721188649) (100684008432373776352466703489866490370455647701984851140050802769772515625) := rfl
  have hBridge2 : q11EdgeS004G006082F00LogP2 = N3.frac (3153228713776058386113279581468264699588401) (21642478673551667994909827299369662159650676600625) := rfl
  have hBridge3 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt4 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge8 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge10 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge9.trans hBridge8
  have hInt11 : (21642478673551667994909827299369662159650676600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (100684008432373776352466703489866490370455647701984851140050802769772515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3153228713776058386113279581468264699588401 : Int) * (1775733289031902557049 : Int) * (100684008432373776352466703489866490370455647701984851140050802769772515625 : Int) = (5599293194983395826358751472650518895346986411742540809721188649 : Int) * 21642478673551667994909827299369662159650676600625 * 4652147748465397567452025 := rfl
  have hBridge15 : (q11EdgeS004G006082F00LogP2 * (q11EdgeS004G006082F00LogY ^ 2)) = N3.frac (5599293194983395826358751472650518895346986411742540809721188649) (100684008432373776352466703489866490370455647701984851140050802769772515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (100684008432373776352466703489866490370455647701984851140050802769772515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (100684008432373776352466703489866490370455647701984851140050802769772515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5599293194983395826358751472650518895346986411742540809721188649 : Int) * 100684008432373776352466703489866490370455647701984851140050802769772515625 = (5599293194983395826358751472650518895346986411742540809721188649 : Int) * 100684008432373776352466703489866490370455647701984851140050802769772515625 := rfl
  have hBridge19 : (q11EdgeS004G006082F00LogP2 * (q11EdgeS004G006082F00LogY ^ 2)) = q11EdgeS004G006082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F00LogY ^ 2) 2 q11EdgeS004G006082F00LogP2 q11EdgeS004G006082F00LogP3 q11EdgeS004G006082F00LogP2_exact hBridge19
theorem q11EdgeS004G006082F00LogP4_exact : (q11EdgeS004G006082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082F00LogP4 := by
  have hBridge1 : q11EdgeS004G006082F00LogP4 = N3.frac (9942851321381815541715933912421458032387796919460149907913773704360577435658813736801) (468396883135138766558129557346050028505996962608916087792920679654915893239169016537350905750390625) := rfl
  have hBridge2 : q11EdgeS004G006082F00LogP3 = N3.frac (5599293194983395826358751472650518895346986411742540809721188649) (100684008432373776352466703489866490370455647701984851140050802769772515625) := rfl
  have hBridge3 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt4 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge8 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge10 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge9.trans hBridge8
  have hInt11 : (100684008432373776352466703489866490370455647701984851140050802769772515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (468396883135138766558129557346050028505996962608916087792920679654915893239169016537350905750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5599293194983395826358751472650518895346986411742540809721188649 : Int) * (1775733289031902557049 : Int) * (468396883135138766558129557346050028505996962608916087792920679654915893239169016537350905750390625 : Int) = (9942851321381815541715933912421458032387796919460149907913773704360577435658813736801 : Int) * 100684008432373776352466703489866490370455647701984851140050802769772515625 * 4652147748465397567452025 := rfl
  have hBridge15 : (q11EdgeS004G006082F00LogP3 * (q11EdgeS004G006082F00LogY ^ 2)) = N3.frac (9942851321381815541715933912421458032387796919460149907913773704360577435658813736801) (468396883135138766558129557346050028505996962608916087792920679654915893239169016537350905750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (468396883135138766558129557346050028505996962608916087792920679654915893239169016537350905750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468396883135138766558129557346050028505996962608916087792920679654915893239169016537350905750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9942851321381815541715933912421458032387796919460149907913773704360577435658813736801 : Int) * 468396883135138766558129557346050028505996962608916087792920679654915893239169016537350905750390625 = (9942851321381815541715933912421458032387796919460149907913773704360577435658813736801 : Int) * 468396883135138766558129557346050028505996962608916087792920679654915893239169016537350905750390625 := rfl
  have hBridge19 : (q11EdgeS004G006082F00LogP3 * (q11EdgeS004G006082F00LogY ^ 2)) = q11EdgeS004G006082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F00LogY ^ 2) 3 q11EdgeS004G006082F00LogP3 q11EdgeS004G006082F00LogP4 q11EdgeS004G006082F00LogP3_exact hBridge19
theorem q11EdgeS004G006082F00LogP5_exact : (q11EdgeS004G006082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082F00LogP5 := by
  have hBridge1 : q11EdgeS004G006082F00LogP5 = N3.frac (17655852079272529718192660433841581047020790481867051081327276399165233073937850580395707500626958773260249) (2179051505265345762524104146562359057822586747582229077989809026988525368581987792199766140112141247075836649346429697265625) := rfl
  have hBridge2 : q11EdgeS004G006082F00LogP4 = N3.frac (9942851321381815541715933912421458032387796919460149907913773704360577435658813736801) (468396883135138766558129557346050028505996962608916087792920679654915893239169016537350905750390625) := rfl
  have hBridge3 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt4 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge8 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge10 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge9.trans hBridge8
  have hInt11 : (468396883135138766558129557346050028505996962608916087792920679654915893239169016537350905750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2179051505265345762524104146562359057822586747582229077989809026988525368581987792199766140112141247075836649346429697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9942851321381815541715933912421458032387796919460149907913773704360577435658813736801 : Int) * (1775733289031902557049 : Int) * (2179051505265345762524104146562359057822586747582229077989809026988525368581987792199766140112141247075836649346429697265625 : Int) = (17655852079272529718192660433841581047020790481867051081327276399165233073937850580395707500626958773260249 : Int) * 468396883135138766558129557346050028505996962608916087792920679654915893239169016537350905750390625 * 4652147748465397567452025 := rfl
  have hBridge15 : (q11EdgeS004G006082F00LogP4 * (q11EdgeS004G006082F00LogY ^ 2)) = N3.frac (17655852079272529718192660433841581047020790481867051081327276399165233073937850580395707500626958773260249) (2179051505265345762524104146562359057822586747582229077989809026988525368581987792199766140112141247075836649346429697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2179051505265345762524104146562359057822586747582229077989809026988525368581987792199766140112141247075836649346429697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2179051505265345762524104146562359057822586747582229077989809026988525368581987792199766140112141247075836649346429697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17655852079272529718192660433841581047020790481867051081327276399165233073937850580395707500626958773260249 : Int) * 2179051505265345762524104146562359057822586747582229077989809026988525368581987792199766140112141247075836649346429697265625 = (17655852079272529718192660433841581047020790481867051081327276399165233073937850580395707500626958773260249 : Int) * 2179051505265345762524104146562359057822586747582229077989809026988525368581987792199766140112141247075836649346429697265625 := rfl
  have hBridge19 : (q11EdgeS004G006082F00LogP4 * (q11EdgeS004G006082F00LogY ^ 2)) = q11EdgeS004G006082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F00LogY ^ 2) 4 q11EdgeS004G006082F00LogP4 q11EdgeS004G006082F00LogP5 q11EdgeS004G006082F00LogP4_exact hBridge19
theorem q11EdgeS004G006082F00LogP6_exact : (q11EdgeS004G006082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082F00LogP6 := by
  have hBridge1 : q11EdgeS004G006082F00LogP6 = N3.frac (31352084283387364752044193197598866860250008063326611397213130802857196754799399736835312514791790884042295965260267149446445201) (10137269554010313701471019265107586399386440217440205993073873751763706986223004929725957553096096141388035986506489476279314684227288311640869140625) := rfl
  have hBridge2 : q11EdgeS004G006082F00LogP5 = N3.frac (17655852079272529718192660433841581047020790481867051081327276399165233073937850580395707500626958773260249) (2179051505265345762524104146562359057822586747582229077989809026988525368581987792199766140112141247075836649346429697265625) := rfl
  have hBridge3 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hInt4 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge8 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge10 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge9.trans hBridge8
  have hInt11 : (2179051505265345762524104146562359057822586747582229077989809026988525368581987792199766140112141247075836649346429697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10137269554010313701471019265107586399386440217440205993073873751763706986223004929725957553096096141388035986506489476279314684227288311640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17655852079272529718192660433841581047020790481867051081327276399165233073937850580395707500626958773260249 : Int) * (1775733289031902557049 : Int) * (10137269554010313701471019265107586399386440217440205993073873751763706986223004929725957553096096141388035986506489476279314684227288311640869140625 : Int) = (31352084283387364752044193197598866860250008063326611397213130802857196754799399736835312514791790884042295965260267149446445201 : Int) * 2179051505265345762524104146562359057822586747582229077989809026988525368581987792199766140112141247075836649346429697265625 * 4652147748465397567452025 := rfl
  have hBridge15 : (q11EdgeS004G006082F00LogP5 * (q11EdgeS004G006082F00LogY ^ 2)) = N3.frac (31352084283387364752044193197598866860250008063326611397213130802857196754799399736835312514791790884042295965260267149446445201) (10137269554010313701471019265107586399386440217440205993073873751763706986223004929725957553096096141388035986506489476279314684227288311640869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10137269554010313701471019265107586399386440217440205993073873751763706986223004929725957553096096141388035986506489476279314684227288311640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10137269554010313701471019265107586399386440217440205993073873751763706986223004929725957553096096141388035986506489476279314684227288311640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31352084283387364752044193197598866860250008063326611397213130802857196754799399736835312514791790884042295965260267149446445201 : Int) * 10137269554010313701471019265107586399386440217440205993073873751763706986223004929725957553096096141388035986506489476279314684227288311640869140625 = (31352084283387364752044193197598866860250008063326611397213130802857196754799399736835312514791790884042295965260267149446445201 : Int) * 10137269554010313701471019265107586399386440217440205993073873751763706986223004929725957553096096141388035986506489476279314684227288311640869140625 := rfl
  have hBridge19 : (q11EdgeS004G006082F00LogP5 * (q11EdgeS004G006082F00LogY ^ 2)) = q11EdgeS004G006082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F00LogY ^ 2) 5 q11EdgeS004G006082F00LogP5 q11EdgeS004G006082F00LogP6 q11EdgeS004G006082F00LogP5_exact hBridge19
def q11EdgeS004G006082F00LogPositive : QI := ⟨((2243401949793 : Rat) / 1099511627776), ((2243401949795 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082F00LogPositive_exact : logPos q11EdgeS004G006082F00LogArgument q11EdgeS004G006082F00LogK = q11EdgeS004G006082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082F00LogArgument q11EdgeS004G006082F00LogK q11EdgeS004G006082F00LogDown q11EdgeS004G006082F00LogUp q11EdgeS004G006082F00LogY q11EdgeS004G006082F00LogH0 q11EdgeS004G006082F00LogP6 q11EdgeS004G006082F00LogPositive
    q11EdgeS004G006082F00LogDown_exact q11EdgeS004G006082F00LogUp_exact q11EdgeS004G006082F00LogY_exact q11EdgeS004G006082F00LogH0_exact q11EdgeS004G006082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F00LogDown = N3.frac (1057372177269) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082F00LogUp = N3.frac (528686088635) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G006082F00LogY = N3.frac (-42139450507) (2156883805045) := rfl
  have hBridge7 : q11EdgeS004G006082F00LogH0 = N3.frac (19613959362821021399250392242987873878594713865655896758532670421162093541812638789109502563545876700155409347950372614114956) (19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625) := rfl
  have hBridge8 : q11EdgeS004G006082F00LogP6 = N3.frac (31352084283387364752044193197598866860250008063326611397213130802857196754799399736835312514791790884042295965260267149446445201) (10137269554010313701471019265107586399386440217440205993073873751763706986223004929725957553096096141388035986506489476279314684227288311640869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1057372177269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057372177268 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2156883805045 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2156883805044 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-42139450507 : Int) * 1 < (0 : Int) * 2156883805045 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42139450506 rfl
  have hBridge16 : q11EdgeS004G006082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G006082F00LogY) = N3.frac (42139450507) (2156883805045) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-42139450507) (2156883805045))
  have hInt18 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-42139450507 : Int) * (19613959362821021399250392242987873878594713865655896758532670421162093541812638789109502563545876700155409347950372614114956 : Int) * (42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125 : Int) = (-826521469815905687152899790823724229108200071653633308548889195155102886229718027320748293879931093630123351426279868664705397970482692 : Int) * 2156883805045 * 19611463547388111862716937319061231520403280728240061701908281242896728317237890129797895261009271223682529844117867275390625 := rfl
  have hBridge22 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogH0) = N3.frac (-826521469815905687152899790823724229108200071653633308548889195155102886229718027320748293879931093630123351426279868664705397970482692) (42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-826521469815905687152899790823724229108200071653633308548889195155102886229718027320748293879931093630123351426279868664705397970482692 : Int) * (42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125 : Int) = (-1653042939631811374305799581647448458216400143307266617097778390310205772459436054641496587759862187260246702852559737329410795940965384 : Int) * 1 * 42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogH0)) = N3.frac (-1653042939631811374305799581647448458216400143307266617097778390310205772459436054641496587759862187260246702852559737329410795940965384) (42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10137269554010313701471019265107586399386440217440205993073873751763706986223004929725957553096096141388035986506489476279314684227288311640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21864912528420595555602910246319750554404716229569848672109789733482054104179124265741116156228065465972169366415507298182577525341096259234211599562169189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42139450507 : Int) * (31352084283387364752044193197598866860250008063326611397213130802857196754799399736835312514791790884042295965260267149446445201 : Int) * (21864912528420595555602910246319750554404716229569848672109789733482054104179124265741116156228065465972169366415507298182577525341096259234211599562169189453125 : Int) = (1321159603951094419277922606326963521296787700430902662748884843197518016837630319923680476526946377367994106922730818917696449994627166907 : Int) * 2156883805045 * 10137269554010313701471019265107586399386440217440205993073873751763706986223004929725957553096096141388035986506489476279314684227288311640869140625 := rfl
  have hBridge32 : ((-q11EdgeS004G006082F00LogY) * q11EdgeS004G006082F00LogP6) = N3.frac (1321159603951094419277922606326963521296787700430902662748884843197518016837630319923680476526946377367994106922730818917696449994627166907) (21864912528420595555602910246319750554404716229569848672109789733482054104179124265741116156228065465972169366415507298182577525341096259234211599562169189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2156883805045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-42139450507 : Int) * (-42139450507 : Int) * (4652147748465397567452025 : Int) = (1775733289031902557049 : Int) * 2156883805045 * 2156883805045 := rfl
  have hBridge37 : (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) = N3.frac (1775733289031902557049) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G006082F00LogY ^ 2) = (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogY) := pow_two q11EdgeS004G006082F00LogY
  have hBridge39 : (q11EdgeS004G006082F00LogY ^ 2) = N3.frac (1775733289031902557049) (4652147748465397567452025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4652147748465397567452025 - (1775733289031902557049 : Int) * 1) * (4652147748465397567452025 : Int) = (4650372015176365664894976 : Int) * 1 * 4652147748465397567452025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G006082F00LogY ^ 2)) = N3.frac (4650372015176365664894976) (4652147748465397567452025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (21864912528420595555602910246319750554404716229569848672109789733482054104179124265741116156228065465972169366415507298182577525341096259234211599562169189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4652147748465397567452025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21856566651389648986905895894911033024036979458959251065124152599042502402475872201598896476081762625182654810722614424076416408383366870653144452300800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4650372015176365664894976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1321159603951094419277922606326963521296787700430902662748884843197518016837630319923680476526946377367994106922730818917696449994627166907 : Int) * 4652147748465397567452025 * (21856566651389648986905895894911033024036979458959251065124152599042502402475872201598896476081762625182654810722614424076416408383366870653144452300800000000000 : Int) = (1321159603951094419277922606326963521296787700430902662748884843197518016837630319923680476526946377367994106922730818917696449994627166907 : Int) * 21864912528420595555602910246319750554404716229569848672109789733482054104179124265741116156228065465972169366415507298182577525341096259234211599562169189453125 * (4650372015176365664894976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G006082F00LogY) * q11EdgeS004G006082F00LogP6) / ((1 : Rat) - (q11EdgeS004G006082F00LogY ^ 2))) = N3.frac (1321159603951094419277922606326963521296787700430902662748884843197518016837630319923680476526946377367994106922730818917696449994627166907) (21856566651389648986905895894911033024036979458959251065124152599042502402475872201598896476081762625182654810722614424076416408383366870653144452300800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (21856566651389648986905895894911033024036979458959251065124152599042502402475872201598896476081762625182654810722614424076416408383366870653144452300800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10928283325694824493452947947455516512018489729479625532562076299521251201237936100799448238040881312591327405361307212038208204191683435326572226150400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1321159603951094419277922606326963521296787700430902662748884843197518016837630319923680476526946377367994106922730818917696449994627166907 : Int) * (10928283325694824493452947947455516512018489729479625532562076299521251201237936100799448238040881312591327405361307212038208204191683435326572226150400000000000 : Int) = (1321159603951094419277922606326963521296787700430902662748884843197518016837630319923680476526946377367994106922730818917696449994627166907 : Int) * 1 * 21856566651389648986905895894911033024036979458959251065124152599042502402475872201598896476081762625182654810722614424076416408383366870653144452300800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G006082F00LogY) * q11EdgeS004G006082F00LogP6) / ((1 : Rat) - (q11EdgeS004G006082F00LogY ^ 2)))) = N3.frac (1321159603951094419277922606326963521296787700430902662748884843197518016837630319923680476526946377367994106922730818917696449994627166907) (10928283325694824493452947947455516512018489729479625532562076299521251201237936100799448238040881312591327405361307212038208204191683435326572226150400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G006082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G006082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G006082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G006082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((528686088635 : Int) * 1099511627776 - (1057372177269 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G006082F00LogUp - q11EdgeS004G006082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1057372177269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1057372177269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1057372177269 : Int) = (1 : Int) * 1099511627776 * (1057372177269 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G006082F00LogUp - q11EdgeS004G006082F00LogDown) / q11EdgeS004G006082F00LogDown) = N3.frac (1) (1057372177269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10928283325694824493452947947455516512018489729479625532562076299521251201237936100799448238040881312591327405361307212038208204191683435326572226150400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6556969995416894696071768768473309907211093837687775319537245779712750720742761660479668942824528787554796443216784327222924922515010061195943335690240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1653042939631811374305799581647448458216400143307266617097778390310205772459436054641496587759862187260246702852559737329410795940965384 : Int) * 10928283325694824493452947947455516512018489729479625532562076299521251201237936100799448238040881312591327405361307212038208204191683435326572226150400000000000 - (1321159603951094419277922606326963521296787700430902662748884843197518016837630319923680476526946377367994106922730818917696449994627166907 : Int) * 42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125) * (6556969995416894696071768768473309907211093837687775319537245779712750720742761660479668942824528787554796443216784327222924922515010061195943335690240000000000 : Int) = (-256242154211621667866742379535174550153010946500520202132777783039471067590063699934902999599819202391439915161688855994763188037109659793629030578604656683837 : Int) * 42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125 * 10928283325694824493452947947455516512018489729479625532562076299521251201237936100799448238040881312591327405361307212038208204191683435326572226150400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F00LogY) * q11EdgeS004G006082F00LogP6) / ((1 : Rat) - (q11EdgeS004G006082F00LogY ^ 2))))) = N3.frac (-256242154211621667866742379535174550153010946500520202132777783039471067590063699934902999599819202391439915161688855994763188037109659793629030578604656683837) (6556969995416894696071768768473309907211093837687775319537245779712750720742761660479668942824528787554796443216784327222924922515010061195943335690240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G006082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6556969995416894696071768768473309907211093837687775319537245779712750720742761660479668942824528787554796443216784327222924922515010061195943335690240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (320164550557465561331629334398110835313041691293348404274279579087536656286267659203108835098853944704824045078944547227681880982178225644333170688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-256242154211621667866742379535174550153010946500520202132777783039471067590063699934902999599819202391439915161688855994763188037109659793629030578604656683837 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 6556969995416894696071768768473309907211093837687775319537245779712750720742761660479668942824528787554796443216784327222924922515010061195943335690240000000000) * (320164550557465561331629334398110835313041691293348404274279579087536656286267659203108835098853944704824045078944547227681880982178225644333170688000000000000000000000 : Int) = (653251642666333621079866354316723958237259608424013664205910871576898898873001729604755040999927229973567236169986658152927726996370808163839931482985193378446025791063 : Int) * 6556969995416894696071768768473309907211093837687775319537245779712750720742761660479668942824528787554796443216784327222924922515010061195943335690240000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F00LogY) * q11EdgeS004G006082F00LogP6) / ((1 : Rat) - (q11EdgeS004G006082F00LogY ^ 2))))) + ((q11EdgeS004G006082F00LogK : Rat) * L2.lo)) = N3.frac (653251642666333621079866354316723958237259608424013664205910871576898898873001729604755040999927229973567236169986658152927726996370808163839931482985193378446025791063) (320164550557465561331629334398110835313041691293348404274279579087536656286267659203108835098853944704824045078944547227681880982178225644333170688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10928283325694824493452947947455516512018489729479625532562076299521251201237936100799448238040881312591327405361307212038208204191683435326572226150400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (32784849977084473480358843842366549536055469188438876597686228898563753603713808302398344714122643937773982216083921636114624612575050305979716678451200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1653042939631811374305799581647448458216400143307266617097778390310205772459436054641496587759862187260246702852559737329410795940965384 : Int) * 10928283325694824493452947947455516512018489729479625532562076299521251201237936100799448238040881312591327405361307212038208204191683435326572226150400000000000 + (1321159603951094419277922606326963521296787700430902662748884843197518016837630319923680476526946377367994106922730818917696449994627166907 : Int) * 42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125) * (32784849977084473480358843842366549536055469188438876597686228898563753603713808302398344714122643937773982216083921636114624612575050305979716678451200000000000 : Int) = (-1281210771058108339325784940052166184249387196864639229536108188994769921973825190615329889898070230037657492949282601709607975544011914054638974193055520417743 : Int) * 42299648118591784385855010436505550249071118690027742869817512184775097250865660327606133267398050343958798287272716280414818138720703125 * 10928283325694824493452947947455516512018489729479625532562076299521251201237936100799448238040881312591327405361307212038208204191683435326572226150400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F00LogY) * q11EdgeS004G006082F00LogP6) / ((1 : Rat) - (q11EdgeS004G006082F00LogY ^ 2))))) = N3.frac (-1281210771058108339325784940052166184249387196864639229536108188994769921973825190615329889898070230037657492949282601709607975544011914054638974193055520417743) (32784849977084473480358843842366549536055469188438876597686228898563753603713808302398344714122643937773982216083921636114624612575050305979716678451200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (32784849977084473480358843842366549536055469188438876597686228898563753603713808302398344714122643937773982216083921636114624612575050305979716678451200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1057372177269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (32784849977084473480358843842366549536055469188438876597686228898563753603713808302398344714122643937773982216083921636114624612575050305979716678451200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1281210771058108339325784940052166184249387196864639229536108188994769921973825190615329889898070230037657492949282601709607975544011914054638974193055520417743 : Int) * 1057372177269 + (1 : Int) * 32784849977084473480358843842366549536055469188438876597686228898563753603713808302398344714122643937773982216083921636114624612575050305979716678451200000000000) * (32784849977084473480358843842366549536055469188438876597686228898563753603713808302398344714122643937773982216083921636114624612575050305979716678451200000000000 : Int) = (-1281210771027102369354301694226198275586342072966229397574200388767175101652256669773484553356798680025498815745405978381130598783270638881161766948255520417743 : Int) * 32784849977084473480358843842366549536055469188438876597686228898563753603713808302398344714122643937773982216083921636114624612575050305979716678451200000000000 * 1057372177269 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F00LogY) * q11EdgeS004G006082F00LogP6) / ((1 : Rat) - (q11EdgeS004G006082F00LogY ^ 2))))) + ((q11EdgeS004G006082F00LogUp - q11EdgeS004G006082F00LogDown) / q11EdgeS004G006082F00LogDown)) = N3.frac (-1281210771027102369354301694226198275586342072966229397574200388767175101652256669773484553356798680025498815745405978381130598783270638881161766948255520417743) (32784849977084473480358843842366549536055469188438876597686228898563753603713808302398344714122643937773982216083921636114624612575050305979716678451200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G006082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (32784849977084473480358843842366549536055469188438876597686228898563753603713808302398344714122643937773982216083921636114624612575050305979716678451200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (320164550557465561331629334398110835313041691293348404274279579087536656286267659203108835098853944704824045078944547227681880982178225644333170688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1281210771027102369354301694226198275586342072966229397574200388767175101652256669773484553356798680025498815745405978381130598783270638881161766948255520417743 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 32784849977084473480358843842366549536055469188438876597686228898563753603713808302398344714122643937773982216083921636114624612575050305979716678451200000000000) * (320164550557465561331629334398110835313041691293348404274279579087536656286267659203108835098853944704824045078944547227681880982178225644333170688000000000000000000000 : Int) = (653251642666636413756407025736459582217921612242992875745928986166698672955922828399644901404745967833322077910273828401033266918739259579809924254298600740939982334377 : Int) * 32784849977084473480358843842366549536055469188438876597686228898563753603713808302398344714122643937773982216083921636114624612575050305979716678451200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F00LogY) * q11EdgeS004G006082F00LogP6) / ((1 : Rat) - (q11EdgeS004G006082F00LogY ^ 2))))) + ((q11EdgeS004G006082F00LogUp - q11EdgeS004G006082F00LogDown) / q11EdgeS004G006082F00LogDown)) + ((q11EdgeS004G006082F00LogK : Rat) * L2.hi)) = N3.frac (653251642666636413756407025736459582217921612242992875745928986166698672955922828399644901404745967833322077910273828401033266918739259579809924254298600740939982334377) (320164550557465561331629334398110835313041691293348404274279579087536656286267659203108835098853944704824045078944547227681880982178225644333170688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (320164550557465561331629334398110835313041691293348404274279579087536656286267659203108835098853944704824045078944547227681880982178225644333170688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2243401949793 : Int) * 320164550557465561331629334398110835313041691293348404274279579087536656286267659203108835098853944704824045078944547227681880982178225644333170688000000000000000000000 ≤ (653251642666333621079866354316723958237259608424013664205910871576898898873001729604755040999927229973567236169986658152927726996370808163839931482985193378446025791063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188607163573767865039271544109507902787423857723305962907917720063606590055222971617753875251938711549930480820922150907009233986123904800284351657326610889757203365888 rfl
  have hInt115 : (653251642666333621079866354316723958237259608424013664205910871576898898873001729604755040999927229973567236169986658152927726996370808163839931482985193378446025791063 : Int) * 1099511627776 < ((2243401949793 : Int)+1) * 320164550557465561331629334398110835313041691293348404274279579087536656286267659203108835098853944704824045078944547227681880982178225644333170688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131557386983697696292357790288602932525617833570042441366361859023930066231044687585354959846915233154893564258022396320672646996054320844048819030673389110242796634111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F00LogY) * q11EdgeS004G006082F00LogP6) / ((1 : Rat) - (q11EdgeS004G006082F00LogY ^ 2))))) + ((q11EdgeS004G006082F00LogK : Rat) * L2.lo))) = N3.frac (2243401949793) 1099511627776 := root129_rdn_cert (2243401949793 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (320164550557465561331629334398110835313041691293348404274279579087536656286267659203108835098853944704824045078944547227681880982178225644333170688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2243401949795 : Int)-1) * 320164550557465561331629334398110835313041691293348404274279579087536656286267659203108835098853944704824045078944547227681880982178225644333170688000000000000000000000 < (653251642666636413756407025736459582217921612242992875745928986166698672955922828399644901404745967833322077910273828401033266918739259579809924254298600740939982334377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201366681678187785089119064264137632554143489500318495790882268805704870712817676754305818557969209005521632925337583966016042605484513113709027558039660791539592855551 rfl
  have hInt119 : (653251642666636413756407025736459582217921612242992875745928986166698672955922828399644901404745967833322077910273828401033266918739259579809924254298600740939982334377 : Int) * 1099511627776 ≤ (2243401949795 : Int) * 320164550557465561331629334398110835313041691293348404274279579087536656286267659203108835098853944704824045078944547227681880982178225644333170688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118797868879277776242510270133973202758898201793029908483397310281831785573449982448803016540884735699302412153606963261665838376693712530624143129960339208460407144448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F00LogY) * q11EdgeS004G006082F00LogP6) / ((1 : Rat) - (q11EdgeS004G006082F00LogY ^ 2))))) + ((q11EdgeS004G006082F00LogUp - q11EdgeS004G006082F00LogDown) / q11EdgeS004G006082F00LogDown)) + ((q11EdgeS004G006082F00LogK : Rat) * L2.hi))) = N3.frac (2243401949795) 1099511627776 := root129_rup_cert (2243401949795 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G006082F00LogPositive.lo = N3.frac (2243401949793) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G006082F00LogPositive.hi = N3.frac (2243401949795) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2243401949793 : Int) * 1099511627776 = (2243401949793 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082F00LogY) * q11EdgeS004G006082F00LogP6) / ((1 : Rat) - (q11EdgeS004G006082F00LogY ^ 2))))) + ((q11EdgeS004G006082F00LogK : Rat) * L2.lo))) = q11EdgeS004G006082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2243401949795 : Int) * 1099511627776 = (2243401949795 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G006082F00LogY * q11EdgeS004G006082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082F00LogY) * q11EdgeS004G006082F00LogP6) / ((1 : Rat) - (q11EdgeS004G006082F00LogY ^ 2))))) + ((q11EdgeS004G006082F00LogUp - q11EdgeS004G006082F00LogDown) / q11EdgeS004G006082F00LogDown)) + ((q11EdgeS004G006082F00LogK : Rat) * L2.hi))) = q11EdgeS004G006082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G006082F00LogValue : QI := ⟨((2243401949793 : Rat) / 1099511627776), ((2243401949795 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082F00LogValue_exact : logI q11EdgeS004G006082F00LogArgument = q11EdgeS004G006082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082F00LogArgument q11EdgeS004G006082F00LogK q11EdgeS004G006082F00LogPositive q11EdgeS004G006082F00LogValue q11EdgeS004G006082F00LogK_exact q11EdgeS004G006082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F00LogArgument = N3.frac (14178447484839734849091760803418045836888921) (1842937639238312068403657790713748025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt7 : (0 : Int) * 1842937639238312068403657790713748025000000 < (14178447484839734849091760803418045836888921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14178447484839734849091760803418045836888920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082F00LogPositive.lo = N3.frac (2243401949793) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G006082F00LogPositive.hi = N3.frac (2243401949795) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G006082F00LogValue.lo = N3.frac (2243401949793) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G006082F00LogValue.hi = N3.frac (2243401949795) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2243401949793 : Int) * 1099511627776 = (2243401949793 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G006082F00LogPositive.lo = q11EdgeS004G006082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2243401949795 : Int) * 1099511627776 = (2243401949795 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G006082F00LogPositive.hi = q11EdgeS004G006082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082F00AtanMagnitude : Rat := ((1223540142619566888887 : Rat) / 279879569225000000000)
def q11EdgeS004G006082F00AtanReduced : Rat := ((279879569225000000000 : Rat) / 1223540142619566888887)
def q11EdgeS004G006082F00AtanRatio : Rat := ((-104021865719566888887 : Rat) / 5174040139703267555548)
def q11EdgeS004G006082F00AtanDown : Rat := ((-11052605683 : Rat) / 549755813888)
def q11EdgeS004G006082F00AtanUp : Rat := ((-22105211365 : Rat) / 1099511627776)
def q11EdgeS004G006082F00AtanIndex : Nat := 1
theorem q11EdgeS004G006082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082F00AtanArgument = q11EdgeS004G006082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082F00AtanArgument = N3.frac (1223540142619566888887) (279879569225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt5 : (0 : Int) * 279879569225000000000 ≤ (1223540142619566888887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223540142619566888887 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082F00AtanMagnitude = N3.frac (1223540142619566888887) (279879569225000000000) := rfl
  have hInt8 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1223540142619566888887 : Int) * 279879569225000000000 = (1223540142619566888887 : Int) * 279879569225000000000 := rfl
  have hBridge11 : q11EdgeS004G006082F00AtanArgument = q11EdgeS004G006082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082F00AtanMagnitude = q11EdgeS004G006082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G006082F00AtanMagnitude = N3.frac (1223540142619566888887) (279879569225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt5 : (1 : Int) * 279879569225000000000 < (1223540142619566888887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943660573394566888886 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1223540142619566888887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1223540142619566888887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 279879569225000000000 * (1223540142619566888887 : Int) = (279879569225000000000 : Int) * 1 * (1223540142619566888887 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082F00AtanMagnitude) = N3.frac (279879569225000000000) (1223540142619566888887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082F00AtanReduced = N3.frac (279879569225000000000) (1223540142619566888887) := rfl
  have hInt14 : (1223540142619566888887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1223540142619566888887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (279879569225000000000 : Int) * 1223540142619566888887 = (279879569225000000000 : Int) * 1223540142619566888887 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082F00AtanMagnitude) = q11EdgeS004G006082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082F00AtanIndex_exact : atIdx q11EdgeS004G006082F00AtanReduced = q11EdgeS004G006082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G006082F00AtanReduced = N3.frac (279879569225000000000) (1223540142619566888887) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1223540142619566888887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223540142619566888886 rfl
  have hInt12 : (1 : Int) * 1223540142619566888887 ≤ (279879569225000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1015496411180433111113 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1223540142619566888887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223540142619566888886 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (279879569225000000000 : Int) * 8 < (3 : Int) * 1223540142619566888887 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1431583874058700666660 rfl
  have hBridge25 : q11EdgeS004G006082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G006082F00AtanIndex]
theorem q11EdgeS004G006082F00AtanRatio_exact : (q11EdgeS004G006082F00AtanReduced - (q11EdgeS004G006082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082F00AtanReduced * ((q11EdgeS004G006082F00AtanIndex : Rat) / 4)) = q11EdgeS004G006082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G006082F00AtanReduced = N3.frac (279879569225000000000) (1223540142619566888887) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G006082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G006082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G006082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1223540142619566888887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4894160570478267555548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((279879569225000000000 : Int) * 4 - (1 : Int) * 1223540142619566888887) * (4894160570478267555548 : Int) = (-104021865719566888887 : Int) * 1223540142619566888887 * 4 := rfl
  have hBridge16 : (q11EdgeS004G006082F00AtanReduced - ((q11EdgeS004G006082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-104021865719566888887) (4894160570478267555548) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1223540142619566888887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1223540142619566888887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (279879569225000000000 : Int) * (1 : Int) * (1223540142619566888887 : Int) = (69969892306250000000 : Int) * 1223540142619566888887 * 4 := rfl
  have hBridge22 : (q11EdgeS004G006082F00AtanReduced * ((q11EdgeS004G006082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (69969892306250000000) (1223540142619566888887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1223540142619566888887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1223540142619566888887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1223540142619566888887 + (69969892306250000000 : Int) * 1) * (1223540142619566888887 : Int) = (1293510034925816888887 : Int) * 1 * 1223540142619566888887 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082F00AtanReduced * ((q11EdgeS004G006082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1293510034925816888887) (1223540142619566888887) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4894160570478267555548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1223540142619566888887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5174040139703267555548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1293510034925816888887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-104021865719566888887 : Int) * 1223540142619566888887 * (5174040139703267555548 : Int) = (-104021865719566888887 : Int) * 4894160570478267555548 * (1293510034925816888887 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082F00AtanReduced - ((q11EdgeS004G006082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082F00AtanReduced * ((q11EdgeS004G006082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-104021865719566888887) (5174040139703267555548) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082F00AtanRatio = N3.frac (-104021865719566888887) (5174040139703267555548) := rfl
  have hInt35 : (5174040139703267555548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5174040139703267555548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-104021865719566888887 : Int) * 5174040139703267555548 = (-104021865719566888887 : Int) * 5174040139703267555548 := rfl
  have hBridge38 : ((q11EdgeS004G006082F00AtanReduced - ((q11EdgeS004G006082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082F00AtanReduced * ((q11EdgeS004G006082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082F00AtanDown_exact : rdn q11EdgeS004G006082F00AtanRatio = q11EdgeS004G006082F00AtanDown := by
  have hBridge1 : q11EdgeS004G006082F00AtanRatio = N3.frac (-104021865719566888887) (5174040139703267555548) := rfl
  have hInt2 : 0 < (5174040139703267555548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-22105211366 : Int) * 5174040139703267555548 ≤ (-104021865719566888887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2691414302381191033256 rfl
  have hInt4 : (-104021865719566888887 : Int) * 1099511627776 < ((-22105211366 : Int)+1) * 5174040139703267555548 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2482625837322076522291 rfl
  have hBridge5 : (rdn q11EdgeS004G006082F00AtanRatio) = N3.frac (-22105211366) 1099511627776 := root129_rdn_cert (-22105211366 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-22105211366 : Int) * 549755813888 = (-11052605683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082F00AtanRatio) = q11EdgeS004G006082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082F00AtanUp_exact : rup q11EdgeS004G006082F00AtanRatio = q11EdgeS004G006082F00AtanUp := by
  have hBridge1 : q11EdgeS004G006082F00AtanRatio = N3.frac (-104021865719566888887) (5174040139703267555548) := rfl
  have hInt2 : 0 < (5174040139703267555548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-22105211365 : Int)-1) * 5174040139703267555548 < (-104021865719566888887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2691414302381191033255 rfl
  have hInt4 : (-104021865719566888887 : Int) * 1099511627776 ≤ (-22105211365 : Int) * 5174040139703267555548 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2482625837322076522292 rfl
  have hBridge5 : (rup q11EdgeS004G006082F00AtanRatio) = N3.frac (-22105211365) 1099511627776 := root129_rup_cert (-22105211365 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082F00AtanUp = N3.frac (-22105211365) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-22105211365 : Int) * 1099511627776 = (-22105211365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082F00AtanRatio) = q11EdgeS004G006082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082F00AtanH0 : Rat := ((1248087418007224730828182777272809683587992505473796242544261223646617809961722395267031153459065881789527930552164988331 : Rat) / (495 * 2 ^ 390))
def q11EdgeS004G006082F00AtanH1 : Rat := ((1376376615891888804997716810065600893105714164004787803135219226647975609222550383807956287278541 : Rat) / (495 * 2 ^ 312))
def q11EdgeS004G006082F00AtanH2 : Rat := ((2732302730759113436802097775323365946302193182411927413735353154744551291 : Rat) / (495 * 2 ^ 234))
def q11EdgeS004G006082F00AtanH3 : Rat := ((9040199433210685920514836963539440207070843259055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G006082F00AtanH4 : Rat := ((3323446563108775275373583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G006082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082F00AtanP1 : Rat := ((122160092383883896489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G006082F00AtanP2 : Rat := ((14923088171239048372196279959577266527121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G006082F00AtanP3 : Rat := ((1823005829651407137964098954106775841654846342826882475178169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G006082F00AtanP4 : Rat := ((222698560566574805111895365634193419736412160136950391175908001179412340228548641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G006082F00AtanP5 : Rat := ((27204876732570741490139507839096895104510239813346367731738865637913446103599219745180389104345621449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G006082F00AtanP6 : Rat := ((3323350254943015260545850431529490344354597058081554847522274857338117680575766513174816132582652163572371272408294192561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G006082F00AtanH6_exact : hsum (-q11EdgeS004G006082F00AtanDown ^ 2) 6 0 = q11EdgeS004G006082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11052605683 : Int) * (-11052605683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00AtanDown ^ 2) = (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) := pow_two q11EdgeS004G006082F00AtanDown
  have hBridge8 : (q11EdgeS004G006082F00AtanDown ^ 2) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F00AtanDown ^ 2)) = N3.frac (-122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082F00AtanH5_exact : hsum (-q11EdgeS004G006082F00AtanDown ^ 2) 5 1 = q11EdgeS004G006082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11052605683 : Int) * (-11052605683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00AtanDown ^ 2) = (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) := pow_two q11EdgeS004G006082F00AtanDown
  have hBridge8 : (q11EdgeS004G006082F00AtanDown ^ 2) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F00AtanDown ^ 2)) = N3.frac (-122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-122160092383883896489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH6)) = q11EdgeS004G006082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F00AtanDown ^ 2) 5 0 q11EdgeS004G006082F00AtanH6 q11EdgeS004G006082F00AtanH5 q11EdgeS004G006082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7033128467bada96 : q11EdgeS004G006082F00AtanH4 = N3.frac (3323446563108775275373583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanH4_exact : hsum (-q11EdgeS004G006082F00AtanDown ^ 2) 4 2 = q11EdgeS004G006082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11052605683 : Int) * (-11052605683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00AtanDown ^ 2) = (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) := pow_two q11EdgeS004G006082F00AtanDown
  have hBridge8 : (q11EdgeS004G006082F00AtanDown ^ 2) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F00AtanDown ^ 2)) = N3.frac (-122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F00AtanH4 = N3.frac (3323446563108775275373583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7033128467bada96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-122160092383883896489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-122160092383883896489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH5) = N3.frac (-122160092383883896489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-122160092383883896489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323446563108775275373583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH5)) = N3.frac (3323446563108775275373583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323446563108775275373583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323446563108775275373583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH5)) = q11EdgeS004G006082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F00AtanDown ^ 2) 4 1 q11EdgeS004G006082F00AtanH5 q11EdgeS004G006082F00AtanH4 q11EdgeS004G006082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_29ab9d7ada9c3766 : q11EdgeS004G006082F00AtanH3 = N3.frac (9040199433210685920514836963539440207070843259055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanH3_exact : hsum (-q11EdgeS004G006082F00AtanDown ^ 2) 3 3 = q11EdgeS004G006082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11052605683 : Int) * (-11052605683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00AtanDown ^ 2) = (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) := pow_two q11EdgeS004G006082F00AtanDown
  have hBridge8 : (q11EdgeS004G006082F00AtanDown ^ 2) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F00AtanDown ^ 2)) = N3.frac (-122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F00AtanH3 = N3.frac (9040199433210685920514836963539440207070843259055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29ab9d7ada9c3766
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F00AtanH4 = N3.frac (3323446563108775275373583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7033128467bada96
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-122160092383883896489 : Int) * (3323446563108775275373583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-405992539182269410066134127508711007177050087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH4) = N3.frac (-405992539182269410066134127508711007177050087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-405992539182269410066134127508711007177050087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040199433210685920514836963539440207070843259055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH4)) = N3.frac (9040199433210685920514836963539440207070843259055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040199433210685920514836963539440207070843259055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040199433210685920514836963539440207070843259055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH4)) = q11EdgeS004G006082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F00AtanDown ^ 2) 3 2 q11EdgeS004G006082F00AtanH4 q11EdgeS004G006082F00AtanH3 q11EdgeS004G006082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4675db27da20c056 : q11EdgeS004G006082F00AtanH2 = N3.frac (2732302730759113436802097775323365946302193182411927413735353154744551291) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanH2_exact : hsum (-q11EdgeS004G006082F00AtanDown ^ 2) 2 4 = q11EdgeS004G006082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11052605683 : Int) * (-11052605683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00AtanDown ^ 2) = (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) := pow_two q11EdgeS004G006082F00AtanDown
  have hBridge8 : (q11EdgeS004G006082F00AtanDown ^ 2) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F00AtanDown ^ 2)) = N3.frac (-122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F00AtanH2 = N3.frac (2732302730759113436802097775323365946302193182411927413735353154744551291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4675db27da20c056
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F00AtanH3 = N3.frac (9040199433210685920514836963539440207070843259055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29ab9d7ada9c3766
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-122160092383883896489 : Int) * (9040199433210685920514836963539440207070843259055 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-157764513989964604413109227667226573689194113509132421801287575993985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH3) = N3.frac (-157764513989964604413109227667226573689194113509132421801287575993985) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-157764513989964604413109227667226573689194113509132421801287575993985 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732302730759113436802097775323365946302193182411927413735353154744551291 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH3)) = N3.frac (2732302730759113436802097775323365946302193182411927413735353154744551291) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732302730759113436802097775323365946302193182411927413735353154744551291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732302730759113436802097775323365946302193182411927413735353154744551291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH3)) = q11EdgeS004G006082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F00AtanDown ^ 2) 2 3 q11EdgeS004G006082F00AtanH3 q11EdgeS004G006082F00AtanH2 q11EdgeS004G006082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a96f4ea27c634dac : q11EdgeS004G006082F00AtanH1 = N3.frac (1376376615891888804997716810065600893105714164004787803135219226647975609222550383807956287278541) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanH1_exact : hsum (-q11EdgeS004G006082F00AtanDown ^ 2) 1 5 = q11EdgeS004G006082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11052605683 : Int) * (-11052605683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00AtanDown ^ 2) = (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) := pow_two q11EdgeS004G006082F00AtanDown
  have hBridge8 : (q11EdgeS004G006082F00AtanDown ^ 2) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F00AtanDown ^ 2)) = N3.frac (-122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F00AtanH1 = N3.frac (1376376615891888804997716810065600893105714164004787803135219226647975609222550383807956287278541) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a96f4ea27c634dac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F00AtanH2 = N3.frac (2732302730759113436802097775323365946302193182411927413735353154744551291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4675db27da20c056
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-122160092383883896489 : Int) * (2732302730759113436802097775323365946302193182411927413735353154744551291 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-333778354010271545949523988993243259310235170398552494709934643689448409503095699030995317299 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH2) = N3.frac (-333778354010271545949523988993243259310235170398552494709934643689448409503095699030995317299) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-333778354010271545949523988993243259310235170398552494709934643689448409503095699030995317299 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1376376615891888804997716810065600893105714164004787803135219226647975609222550383807956287278541 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH2)) = N3.frac (1376376615891888804997716810065600893105714164004787803135219226647975609222550383807956287278541) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1376376615891888804997716810065600893105714164004787803135219226647975609222550383807956287278541 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1376376615891888804997716810065600893105714164004787803135219226647975609222550383807956287278541 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH2)) = q11EdgeS004G006082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F00AtanDown ^ 2) 1 4 q11EdgeS004G006082F00AtanH2 q11EdgeS004G006082F00AtanH1 q11EdgeS004G006082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b6b0824171b0393a : q11EdgeS004G006082F00AtanH0 = N3.frac (1248087418007224730828182777272809683587992505473796242544261223646617809961722395267031153459065881789527930552164988331) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanH0_exact : hsum (-q11EdgeS004G006082F00AtanDown ^ 2) 0 6 = q11EdgeS004G006082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11052605683 : Int) * (-11052605683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F00AtanDown ^ 2) = (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) := pow_two q11EdgeS004G006082F00AtanDown
  have hBridge8 : (q11EdgeS004G006082F00AtanDown ^ 2) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F00AtanDown ^ 2)) = N3.frac (-122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F00AtanH0 = N3.frac (1248087418007224730828182777272809683587992505473796242544261223646617809961722395267031153459065881789527930552164988331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b6b0824171b0393a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F00AtanH1 = N3.frac (1376376615891888804997716810065600893105714164004787803135219226647975609222550383807956287278541) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a96f4ea27c634dac
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-122160092383883896489 : Int) * (1376376615891888804997716810065600893105714164004787803135219226647975609222550383807956287278541 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-168138294552370616817213099740001756933634614549107896340711399886655759309236902572801495688245711226044180754942549 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH1) = N3.frac (-168138294552370616817213099740001756933634614549107896340711399886655759309236902572801495688245711226044180754942549) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-168138294552370616817213099740001756933634614549107896340711399886655759309236902572801495688245711226044180754942549 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1248087418007224730828182777272809683587992505473796242544261223646617809961722395267031153459065881789527930552164988331 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH1)) = N3.frac (1248087418007224730828182777272809683587992505473796242544261223646617809961722395267031153459065881789527930552164988331) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1248087418007224730828182777272809683587992505473796242544261223646617809961722395267031153459065881789527930552164988331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1248087418007224730828182777272809683587992505473796242544261223646617809961722395267031153459065881789527930552164988331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082F00AtanDown ^ 2)) * q11EdgeS004G006082F00AtanH1)) = q11EdgeS004G006082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F00AtanDown ^ 2) 0 5 q11EdgeS004G006082F00AtanH1 q11EdgeS004G006082F00AtanH0 q11EdgeS004G006082F00AtanH1_exact hBridge33
theorem q11EdgeS004G006082F00AtanP0_exact : (q11EdgeS004G006082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G006082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac3e83f50702ba01 : q11EdgeS004G006082F00AtanP1 = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanP1_exact : (q11EdgeS004G006082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G006082F00AtanP1 = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ac3e83f50702ba01
  have hBridge2 : q11EdgeS004G006082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11052605683 : Int) * (-11052605683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F00AtanDown ^ 2) = (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) := pow_two q11EdgeS004G006082F00AtanDown
  have hBridge10 : (q11EdgeS004G006082F00AtanDown ^ 2) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (122160092383883896489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F00AtanP0 * (q11EdgeS004G006082F00AtanDown ^ 2)) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122160092383883896489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (122160092383883896489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F00AtanP0 * (q11EdgeS004G006082F00AtanDown ^ 2)) = q11EdgeS004G006082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F00AtanDown ^ 2) 0 q11EdgeS004G006082F00AtanP0 q11EdgeS004G006082F00AtanP1 q11EdgeS004G006082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6e1458e8d6a8d792 : q11EdgeS004G006082F00AtanP2 = N3.frac (14923088171239048372196279959577266527121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanP2_exact : (q11EdgeS004G006082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G006082F00AtanP2 = N3.frac (14923088171239048372196279959577266527121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6e1458e8d6a8d792
  have hBridge2 : q11EdgeS004G006082F00AtanP1 = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ac3e83f50702ba01
  have hBridge3 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11052605683 : Int) * (-11052605683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F00AtanDown ^ 2) = (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) := pow_two q11EdgeS004G006082F00AtanDown
  have hBridge10 : (q11EdgeS004G006082F00AtanDown ^ 2) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122160092383883896489 : Int) * (122160092383883896489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14923088171239048372196279959577266527121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F00AtanP1 * (q11EdgeS004G006082F00AtanDown ^ 2)) = N3.frac (14923088171239048372196279959577266527121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14923088171239048372196279959577266527121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14923088171239048372196279959577266527121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F00AtanP1 * (q11EdgeS004G006082F00AtanDown ^ 2)) = q11EdgeS004G006082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F00AtanDown ^ 2) 1 q11EdgeS004G006082F00AtanP1 q11EdgeS004G006082F00AtanP2 q11EdgeS004G006082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_05d710193b3d6e37 : q11EdgeS004G006082F00AtanP3 = N3.frac (1823005829651407137964098954106775841654846342826882475178169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanP3_exact : (q11EdgeS004G006082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G006082F00AtanP3 = N3.frac (1823005829651407137964098954106775841654846342826882475178169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_05d710193b3d6e37
  have hBridge2 : q11EdgeS004G006082F00AtanP2 = N3.frac (14923088171239048372196279959577266527121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6e1458e8d6a8d792
  have hBridge3 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11052605683 : Int) * (-11052605683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F00AtanDown ^ 2) = (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) := pow_two q11EdgeS004G006082F00AtanDown
  have hBridge10 : (q11EdgeS004G006082F00AtanDown ^ 2) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14923088171239048372196279959577266527121 : Int) * (122160092383883896489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1823005829651407137964098954106775841654846342826882475178169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F00AtanP2 * (q11EdgeS004G006082F00AtanDown ^ 2)) = N3.frac (1823005829651407137964098954106775841654846342826882475178169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1823005829651407137964098954106775841654846342826882475178169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1823005829651407137964098954106775841654846342826882475178169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F00AtanP2 * (q11EdgeS004G006082F00AtanDown ^ 2)) = q11EdgeS004G006082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F00AtanDown ^ 2) 2 q11EdgeS004G006082F00AtanP2 q11EdgeS004G006082F00AtanP3 q11EdgeS004G006082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a0e449b5b1277731 : q11EdgeS004G006082F00AtanP4 = N3.frac (222698560566574805111895365634193419736412160136950391175908001179412340228548641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanP4_exact : (q11EdgeS004G006082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G006082F00AtanP4 = N3.frac (222698560566574805111895365634193419736412160136950391175908001179412340228548641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a0e449b5b1277731
  have hBridge2 : q11EdgeS004G006082F00AtanP3 = N3.frac (1823005829651407137964098954106775841654846342826882475178169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_05d710193b3d6e37
  have hBridge3 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11052605683 : Int) * (-11052605683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F00AtanDown ^ 2) = (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) := pow_two q11EdgeS004G006082F00AtanDown
  have hBridge10 : (q11EdgeS004G006082F00AtanDown ^ 2) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1823005829651407137964098954106775841654846342826882475178169 : Int) * (122160092383883896489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (222698560566574805111895365634193419736412160136950391175908001179412340228548641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F00AtanP3 * (q11EdgeS004G006082F00AtanDown ^ 2)) = N3.frac (222698560566574805111895365634193419736412160136950391175908001179412340228548641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222698560566574805111895365634193419736412160136950391175908001179412340228548641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (222698560566574805111895365634193419736412160136950391175908001179412340228548641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F00AtanP3 * (q11EdgeS004G006082F00AtanDown ^ 2)) = q11EdgeS004G006082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F00AtanDown ^ 2) 3 q11EdgeS004G006082F00AtanP3 q11EdgeS004G006082F00AtanP4 q11EdgeS004G006082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_19ec15e8c5846ce1 : q11EdgeS004G006082F00AtanP5 = N3.frac (27204876732570741490139507839096895104510239813346367731738865637913446103599219745180389104345621449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanP5_exact : (q11EdgeS004G006082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G006082F00AtanP5 = N3.frac (27204876732570741490139507839096895104510239813346367731738865637913446103599219745180389104345621449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_19ec15e8c5846ce1
  have hBridge2 : q11EdgeS004G006082F00AtanP4 = N3.frac (222698560566574805111895365634193419736412160136950391175908001179412340228548641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a0e449b5b1277731
  have hBridge3 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11052605683 : Int) * (-11052605683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F00AtanDown ^ 2) = (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) := pow_two q11EdgeS004G006082F00AtanDown
  have hBridge10 : (q11EdgeS004G006082F00AtanDown ^ 2) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222698560566574805111895365634193419736412160136950391175908001179412340228548641 : Int) * (122160092383883896489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (27204876732570741490139507839096895104510239813346367731738865637913446103599219745180389104345621449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F00AtanP4 * (q11EdgeS004G006082F00AtanDown ^ 2)) = N3.frac (27204876732570741490139507839096895104510239813346367731738865637913446103599219745180389104345621449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27204876732570741490139507839096895104510239813346367731738865637913446103599219745180389104345621449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (27204876732570741490139507839096895104510239813346367731738865637913446103599219745180389104345621449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F00AtanP4 * (q11EdgeS004G006082F00AtanDown ^ 2)) = q11EdgeS004G006082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F00AtanDown ^ 2) 4 q11EdgeS004G006082F00AtanP4 q11EdgeS004G006082F00AtanP5 q11EdgeS004G006082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_844188181777c8bb : q11EdgeS004G006082F00AtanP6 = N3.frac (3323350254943015260545850431529490344354597058081554847522274857338117680575766513174816132582652163572371272408294192561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanP6_exact : (q11EdgeS004G006082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G006082F00AtanP6 = N3.frac (3323350254943015260545850431529490344354597058081554847522274857338117680575766513174816132582652163572371272408294192561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_844188181777c8bb
  have hBridge2 : q11EdgeS004G006082F00AtanP5 = N3.frac (27204876732570741490139507839096895104510239813346367731738865637913446103599219745180389104345621449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_19ec15e8c5846ce1
  have hBridge3 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11052605683 : Int) * (-11052605683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122160092383883896489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F00AtanDown ^ 2) = (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanDown) := pow_two q11EdgeS004G006082F00AtanDown
  have hBridge10 : (q11EdgeS004G006082F00AtanDown ^ 2) = N3.frac (122160092383883896489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27204876732570741490139507839096895104510239813346367731738865637913446103599219745180389104345621449 : Int) * (122160092383883896489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3323350254943015260545850431529490344354597058081554847522274857338117680575766513174816132582652163572371272408294192561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F00AtanP5 * (q11EdgeS004G006082F00AtanDown ^ 2)) = N3.frac (3323350254943015260545850431529490344354597058081554847522274857338117680575766513174816132582652163572371272408294192561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3323350254943015260545850431529490344354597058081554847522274857338117680575766513174816132582652163572371272408294192561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3323350254943015260545850431529490344354597058081554847522274857338117680575766513174816132582652163572371272408294192561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F00AtanP5 * (q11EdgeS004G006082F00AtanDown ^ 2)) = q11EdgeS004G006082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F00AtanDown ^ 2) 5 q11EdgeS004G006082F00AtanP5 q11EdgeS004G006082F00AtanP6 q11EdgeS004G006082F00AtanP5_exact hBridge19
def q11EdgeS004G006082F00AtanSeries : QI := ⟨((-54199177434003449367025026288611261230986046086096930704920464789654468007848668901295702645777180054797027154236064389727772228397717790328761093140020941 : Rat) / (6435 * 2 ^ 507)), ((-54199177431551245763316370664639018216772719251245111399815048762706927464023817680333006593301755489183951336750455890914087477450140669752518662142787891 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS004G006082F00AtanShifted : QI := ⟨((57823062479427553213096526872834634340914398906560126859362663285009564190287670584665512943441543669265973388077301938776449132739458538078834064854436398714940033227971 : Rat) / (613689422607421875 * 2 ^ 507)), ((57823062479661413573156370734967281977823717354990925680287519801648991733491791801354579164995406168535990977339273409717779988958936618747663655722495825127554024317757 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G006082F00AtanPositive : QI := ⟨((346079228578871247733570900258779203389946804651355449840914041419622931295677810120530987724302294575860577556384448242246317657869538817341618082185828396124624402930883 : Rat) / (613689422607421875 * 2 ^ 507)), ((346079228579105108094916405043873989267428320102904266273198400595337500557651766539472167042771689348120942011132088246590111637402057001583708967357645909957780940104509 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G006082F00AtanValue : QI := ⟨((1479854171337 : Rat) / 1099511627776), ((1479854171339 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5797cab8526aed41 : q11EdgeS004G006082F00AtanSeries.lo = N3.frac (-54199177434003449367025026288611261230986046086096930704920464789654468007848668901295702645777180054797027154236064389727772228397717790328761093140020941) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d4544ae0572004e : q11EdgeS004G006082F00AtanSeries.hi = N3.frac (-54199177431551245763316370664639018216772719251245111399815048762706927464023817680333006593301755489183951336750455890914087477450140669752518662142787891) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanSeries_exact : atser q11EdgeS004G006082F00AtanRatio = q11EdgeS004G006082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082F00AtanRatio q11EdgeS004G006082F00AtanDown q11EdgeS004G006082F00AtanUp q11EdgeS004G006082F00AtanH0 q11EdgeS004G006082F00AtanP6 q11EdgeS004G006082F00AtanSeries
    q11EdgeS004G006082F00AtanDown_exact q11EdgeS004G006082F00AtanUp_exact q11EdgeS004G006082F00AtanH0_exact q11EdgeS004G006082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F00AtanDown = N3.frac (-11052605683) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G006082F00AtanUp = N3.frac (-22105211365) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G006082F00AtanH0 = N3.frac (1248087418007224730828182777272809683587992505473796242544261223646617809961722395267031153459065881789527930552164988331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b6b0824171b0393a
  have hBridge7 : q11EdgeS004G006082F00AtanP6 = N3.frac (3323350254943015260545850431529490344354597058081554847522274857338117680575766513174816132582652163572371272408294192561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_844188181777c8bb
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-11052605683 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11052605682 rfl
  have hBridge11 : q11EdgeS004G006082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-11052605683 : Int) * (1248087418007224730828182777272809683587992505473796242544261223646617809961722395267031153459065881789527930552164988331 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-13794618089147448595009718260648179550202077796561088957928747979513141990111946958396760829259716672938342615108088077980839285073 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanH0) = N3.frac (-13794618089147448595009718260648179550202077796561088957928747979513141990111946958396760829259716672938342615108088077980839285073) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G006082F00AtanDown) = N3.frac (11052605683) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11052605683) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11052605683 : Int) * (3323350254943015260545850431529490344354597058081554847522274857338117680575766513174816132582652163572371272408294192561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (36731679914382669309864792161590847362107246411327274185200893557303293728854495675597067159463102770312236307205853489035604924163 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G006082F00AtanDown) * q11EdgeS004G006082F00AtanP6) = N3.frac (36731679914382669309864792161590847362107246411327274185200893557303293728854495675597067159463102770312236307205853489035604924163) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (36731679914382669309864792161590847362107246411327274185200893557303293728854495675597067159463102770312236307205853489035604924163 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (36731679914382669309864792161590847362107246411327274185200893557303293728854495675597067159463102770312236307205853489035604924163 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G006082F00AtanDown) * q11EdgeS004G006082F00AtanP6) / (13 : Rat)) = N3.frac (36731679914382669309864792161590847362107246411327274185200893557303293728854495675597067159463102770312236307205853489035604924163) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-13794618089147448595009718260648179550202077796561088957928747979513141990111946958396760829259716672938342615108088077980839285073 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (36731679914382669309864792161590847362107246411327274185200893557303293728854495675597067159463102770312236307205853489035604924163 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-54199177434003449367025026288611261230986046086096930704920464789654468007848668901295702645777180054797027154236064389727772228397717790328761093140020941 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanH0) - (((-q11EdgeS004G006082F00AtanDown) * q11EdgeS004G006082F00AtanP6) / (13 : Rat))) = N3.frac (-54199177434003449367025026288611261230986046086096930704920464789654468007848668901295702645777180054797027154236064389727772228397717790328761093140020941) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-13794618089147448595009718260648179550202077796561088957928747979513141990111946958396760829259716672938342615108088077980839285073 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (36731679914382669309864792161590847362107246411327274185200893557303293728854495675597067159463102770312236307205853489035604924163 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-54199177434003449366988661925496022388369279941856955766031978615707254006405320016673972384985614104078186057748195917985163114453583995374615844265099571 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanH0) + (((-q11EdgeS004G006082F00AtanDown) * q11EdgeS004G006082F00AtanP6) / (13 : Rat))) = N3.frac (-54199177434003449366988661925496022388369279941856955766031978615707254006405320016673972384985614104078186057748195917985163114453583995374615844265099571) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-22105211365 : Int) * 549755813888 - (-11052605683 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G006082F00AtanUp - q11EdgeS004G006082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-54199177434003449366988661925496022388369279941856955766031978615707254006405320016673972384985614104078186057748195917985163114453583995374615844265099571 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-54199177431551245763316370664639018216772719251245111399815048762706927464023817680333006593301755489183951336750455890914087477450140669752518662142787891 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanH0) + (((-q11EdgeS004G006082F00AtanDown) * q11EdgeS004G006082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G006082F00AtanUp - q11EdgeS004G006082F00AtanDown)) = N3.frac (-54199177431551245763316370664639018216772719251245111399815048762706927464023817680333006593301755489183951336750455890914087477450140669752518662142787891) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G006082F00AtanSeries.lo = N3.frac (-54199177434003449367025026288611261230986046086096930704920464789654468007848668901295702645777180054797027154236064389727772228397717790328761093140020941) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5797cab8526aed41
  have hBridge53 : q11EdgeS004G006082F00AtanSeries.hi = N3.frac (-54199177431551245763316370664639018216772719251245111399815048762706927464023817680333006593301755489183951336750455890914087477450140669752518662142787891) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d4544ae0572004e
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-54199177434003449367025026288611261230986046086096930704920464789654468007848668901295702645777180054797027154236064389727772228397717790328761093140020941 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-54199177434003449367025026288611261230986046086096930704920464789654468007848668901295702645777180054797027154236064389727772228397717790328761093140020941 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanH0) - (((-q11EdgeS004G006082F00AtanDown) * q11EdgeS004G006082F00AtanP6) / (13 : Rat))) = q11EdgeS004G006082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-54199177431551245763316370664639018216772719251245111399815048762706927464023817680333006593301755489183951336750455890914087477450140669752518662142787891 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-54199177431551245763316370664639018216772719251245111399815048762706927464023817680333006593301755489183951336750455890914087477450140669752518662142787891 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G006082F00AtanDown * q11EdgeS004G006082F00AtanH0) + (((-q11EdgeS004G006082F00AtanDown) * q11EdgeS004G006082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G006082F00AtanUp - q11EdgeS004G006082F00AtanDown)) = q11EdgeS004G006082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c992e45a75686612 : q11EdgeS004G006082F00AtanShifted.lo = N3.frac (57823062479427553213096526872834634340914398906560126859362663285009564190287670584665512943441543669265973388077301938776449132739458538078834064854436398714940033227971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a7467421d926992 : q11EdgeS004G006082F00AtanShifted.hi = N3.frac (57823062479661413573156370734967281977823717354990925680287519801648991733491791801354579164995406168535990977339273409717779988958936618747663655722495825127554024317757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanShifted_exact : atanS q11EdgeS004G006082F00AtanReduced = q11EdgeS004G006082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082F00AtanReduced q11EdgeS004G006082F00AtanRatio q11EdgeS004G006082F00AtanIndex q11EdgeS004G006082F00AtanSeries q11EdgeS004G006082F00AtanShifted
    q11EdgeS004G006082F00AtanIndex_exact q11EdgeS004G006082F00AtanRatio_exact q11EdgeS004G006082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082F00AtanSeries.lo = N3.frac (-54199177434003449367025026288611261230986046086096930704920464789654468007848668901295702645777180054797027154236064389727772228397717790328761093140020941) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5797cab8526aed41
  have hBridge9 : q11EdgeS004G006082F00AtanSeries.hi = N3.frac (-54199177431551245763316370664639018216772719251245111399815048762706927464023817680333006593301755489183951336750455890914087477450140669752518662142787891) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d4544ae0572004e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-54199177434003449367025026288611261230986046086096930704920464789654468007848668901295702645777180054797027154236064389727772228397717790328761093140020941 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (57823062479427553213096526872834634340914398906560126859362663285009564190287670584665512943441543669265973388077301938776449132739458538078834064854436398714940033227971 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G006082F00AtanSeries.lo) = N3.frac (57823062479427553213096526872834634340914398906560126859362663285009564190287670584665512943441543669265973388077301938776449132739458538078834064854436398714940033227971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-54199177431551245763316370664639018216772719251245111399815048762706927464023817680333006593301755489183951336750455890914087477450140669752518662142787891 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (57823062479661413573156370734967281977823717354990925680287519801648991733491791801354579164995406168535990977339273409717779988958936618747663655722495825127554024317757 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G006082F00AtanSeries.hi) = N3.frac (57823062479661413573156370734967281977823717354990925680287519801648991733491791801354579164995406168535990977339273409717779988958936618747663655722495825127554024317757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082F00AtanShifted.lo = N3.frac (57823062479427553213096526872834634340914398906560126859362663285009564190287670584665512943441543669265973388077301938776449132739458538078834064854436398714940033227971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c992e45a75686612
  have hBridge21 : q11EdgeS004G006082F00AtanShifted.hi = N3.frac (57823062479661413573156370734967281977823717354990925680287519801648991733491791801354579164995406168535990977339273409717779988958936618747663655722495825127554024317757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a7467421d926992
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (57823062479427553213096526872834634340914398906560126859362663285009564190287670584665512943441543669265973388077301938776449132739458538078834064854436398714940033227971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (57823062479427553213096526872834634340914398906560126859362663285009564190287670584665512943441543669265973388077301938776449132739458538078834064854436398714940033227971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G006082F00AtanSeries.lo) = q11EdgeS004G006082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (57823062479661413573156370734967281977823717354990925680287519801648991733491791801354579164995406168535990977339273409717779988958936618747663655722495825127554024317757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (57823062479661413573156370734967281977823717354990925680287519801648991733491791801354579164995406168535990977339273409717779988958936618747663655722495825127554024317757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G006082F00AtanSeries.hi) = q11EdgeS004G006082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b2cfbd3a86a4cc76 : q11EdgeS004G006082F00AtanPositive.lo = N3.frac (346079228578871247733570900258779203389946804651355449840914041419622931295677810120530987724302294575860577556384448242246317657869538817341618082185828396124624402930883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71373d829ea52a66 : q11EdgeS004G006082F00AtanPositive.hi = N3.frac (346079228579105108094916405043873989267428320102904266273198400595337500557651766539472167042771689348120942011132088246590111637402057001583708967357645909957780940104509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G006082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F00AtanPositive_exact : atanP q11EdgeS004G006082F00AtanMagnitude = q11EdgeS004G006082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082F00AtanMagnitude q11EdgeS004G006082F00AtanReduced q11EdgeS004G006082F00AtanShifted q11EdgeS004G006082F00AtanPositive
    q11EdgeS004G006082F00AtanReduced_exact q11EdgeS004G006082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F00AtanMagnitude = N3.frac (1223540142619566888887) (279879569225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt7 : (1 : Int) * 279879569225000000000 < (1223540142619566888887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943660573394566888886 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082F00AtanShifted.lo = N3.frac (57823062479427553213096526872834634340914398906560126859362663285009564190287670584665512943441543669265973388077301938776449132739458538078834064854436398714940033227971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c992e45a75686612
  have hBridge24 : q11EdgeS004G006082F00AtanShifted.hi = N3.frac (57823062479661413573156370734967281977823717354990925680287519801648991733491791801354579164995406168535990977339273409717779988958936618747663655722495825127554024317757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a7467421d926992
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (57823062479661413573156370734967281977823717354990925680287519801648991733491791801354579164995406168535990977339273409717779988958936618747663655722495825127554024317757 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (346079228578871247733570900258779203389946804651355449840914041419622931295677810120530987724302294575860577556384448242246317657869538817341618082185828396124624402930883 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082F00AtanShifted.hi) = N3.frac (346079228578871247733570900258779203389946804651355449840914041419622931295677810120530987724302294575860577556384448242246317657869538817341618082185828396124624402930883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (57823062479427553213096526872834634340914398906560126859362663285009564190287670584665512943441543669265973388077301938776449132739458538078834064854436398714940033227971 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (346079228579105108094916405043873989267428320102904266273198400595337500557651766539472167042771689348120942011132088246590111637402057001583708967357645909957780940104509 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082F00AtanShifted.lo) = N3.frac (346079228579105108094916405043873989267428320102904266273198400595337500557651766539472167042771689348120942011132088246590111637402057001583708967357645909957780940104509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082F00AtanPositive.lo = N3.frac (346079228578871247733570900258779203389946804651355449840914041419622931295677810120530987724302294575860577556384448242246317657869538817341618082185828396124624402930883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2cfbd3a86a4cc76
  have hBridge46 : q11EdgeS004G006082F00AtanPositive.hi = N3.frac (346079228579105108094916405043873989267428320102904266273198400595337500557651766539472167042771689348120942011132088246590111637402057001583708967357645909957780940104509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71373d829ea52a66
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (346079228578871247733570900258779203389946804651355449840914041419622931295677810120530987724302294575860577556384448242246317657869538817341618082185828396124624402930883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (346079228578871247733570900258779203389946804651355449840914041419622931295677810120530987724302294575860577556384448242246317657869538817341618082185828396124624402930883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082F00AtanShifted.hi) = q11EdgeS004G006082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (346079228579105108094916405043873989267428320102904266273198400595337500557651766539472167042771689348120942011132088246590111637402057001583708967357645909957780940104509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (346079228579105108094916405043873989267428320102904266273198400595337500557651766539472167042771689348120942011132088246590111637402057001583708967357645909957780940104509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082F00AtanShifted.lo) = q11EdgeS004G006082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082F00AtanValue_exact : atanI q11EdgeS004G006082F00AtanArgument = q11EdgeS004G006082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082F00AtanArgument q11EdgeS004G006082F00AtanMagnitude q11EdgeS004G006082F00AtanPositive q11EdgeS004G006082F00AtanValue
    q11EdgeS004G006082F00AtanMagnitude_exact q11EdgeS004G006082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F00AtanArgument = N3.frac (1223540142619566888887) (279879569225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt7 : (0 : Int) * 279879569225000000000 ≤ (1223540142619566888887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223540142619566888887 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082F00AtanPositive.lo = N3.frac (346079228578871247733570900258779203389946804651355449840914041419622931295677810120530987724302294575860577556384448242246317657869538817341618082185828396124624402930883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2cfbd3a86a4cc76
  have hBridge10 : q11EdgeS004G006082F00AtanPositive.hi = N3.frac (346079228579105108094916405043873989267428320102904266273198400595337500557651766539472167042771689348120942011132088246590111637402057001583708967357645909957780940104509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71373d829ea52a66
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1479854171337 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (346079228578871247733570900258779203389946804651355449840914041419622931295677810120530987724302294575860577556384448242246317657869538817341618082185828396124624402930883 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117568510741141550490310059339203347043344610157643472813770418419365252786107545498807113444685052023795404152421628253307916373901761443219982563173107423147272551006208 rfl
  have hInt13 : (346079228578871247733570900258779203389946804651355449840914041419622931295677810120530987724302294575860577556384448242246317657869538817341618082185828396124624402930883 : Int) * 1099511627776 < ((1479854171337 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 139563673851286097624129341284400175228555921657384870940196622031057366596998909099262259652448654656697220510186392461344342486849856040888526653594892576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS004G006082F00AtanPositive.lo) = N3.frac (1479854171337) 1099511627776 := root129_rdn_cert (1479854171337 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1479854171339 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (346079228579105108094916405043873989267428320102904266273198400595337500557651766539472167042771689348120942011132088246590111637402057001583708967357645909957780940104509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117568512723993418175835741315477382255178894129807764454771035160622434511900961748128287233089477869891131960314236698043553793491365968109249421524448891136250147241983 rfl
  have hInt17 : (346079228579105108094916405043873989267428320102904266273198400595337500557651766539472167042771689348120942011132088246590111637402057001583708967357645909957780940104509 : Int) * 1099511627776 ≤ (1479854171339 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 139563671868434229938603659308126140016721637685220579299196005289800184871205492849941085864044228810601492702293784016608705067260251515999259795243551108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS004G006082F00AtanPositive.hi) = N3.frac (1479854171339) 1099511627776 := root129_rup_cert (1479854171339 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082F00AtanValue.lo = N3.frac (1479854171337) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G006082F00AtanValue.hi = N3.frac (1479854171339) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1479854171337 : Int) * 1099511627776 = (1479854171337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082F00AtanPositive.lo) = q11EdgeS004G006082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1479854171339 : Int) * 1099511627776 = (1479854171339 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082F00AtanPositive.hi) = q11EdgeS004G006082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082F00 : EV := ⟨⟨((487640632795 : Rat) / 549755813888), ((975281265595 : Rat) / 1099511627776)⟩, ⟨((2243401949793 : Rat) / 2199023255552), ((2243401949795 : Rat) / 2199023255552)⟩, ⟨((1479854171337 : Rat) / 1099511627776), ((1479854171339 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G006082F00AtU_exact : edge q11EdgeS004G006082F00U q11EdgeS004G006082Y = q11EdgeS004G006082F00 := by
  refine q11Edge082_exact q11EdgeS004G006082F00U q11EdgeS004G006082Y q11EdgeS004G006082F00LogArgument q11EdgeS004G006082F00AtanArgument q11EdgeS004G006082F00LogValue q11EdgeS004G006082F00AtanValue q11EdgeS004G006082F00
    q11EdgeS004G006082F00LogArgument_exact q11EdgeS004G006082F00AtanArgument_exact q11EdgeS004G006082F00LogValue_exact q11EdgeS004G006082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F00U = N3.frac (3670620427858700666661) (1357548392963695445000) := rfl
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
  have hInt18 : (0 : Int) * 1357548392963695445000 ≤ (3670620427858700666661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3670620427858700666661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082F00LogValue.lo = N3.frac (2243401949793) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G006082F00LogValue.hi = N3.frac (2243401949795) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2243401949793 : Int) * (2199023255552 : Int) = (2243401949793 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.lo) = N3.frac (2243401949793) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2243401949795 : Int) * (2199023255552 : Int) = (2243401949795 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.hi) = N3.frac (2243401949795) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082F00AtanValue.lo = N3.frac (1479854171337) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G006082F00AtanValue.hi = N3.frac (1479854171339) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2243401949793 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (44378694241 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.lo) - (1 : Rat)) = N3.frac (44378694241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3670620427858700666661 : Int) * (44378694241 : Int) * (2985280486664411367208533360640000 : Int) = (162897341642709875237291381399301 : Int) * 1357548392963695445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.lo) - (1 : Rat))) = N3.frac (162897341642709875237291381399301) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (1479854171337 : Int) * (4664500760413142761263333376 : Int) = (3882946387402677209098359375 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082F00AtanValue.lo) = N3.frac (3882946387402677209098359375) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((162897341642709875237291381399301 : Int) * 4664500760413142761263333376 + (3882946387402677209098359375 : Int) * 2985280486664411367208533360640000) * (2985280486664411367208533360640000 : Int) = (2647983029580423289060241381399301 : Int) * 2985280486664411367208533360640000 * 4664500760413142761263333376 := rfl
  have hBridge57 : ((q11EdgeS004G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F00AtanValue.lo)) = N3.frac (2647983029580423289060241381399301) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2243401949795 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (44378694243 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.hi) - (1 : Rat)) = N3.frac (44378694243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3670620427858700666661 : Int) * (44378694243 : Int) * (2985280486664411367208533360640000 : Int) = (162897341650051116093008782732623 : Int) * 1357548392963695445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.hi) - (1 : Rat))) = N3.frac (162897341650051116093008782732623) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (1479854171339 : Int) * (4664500760413142761263333376 : Int) = (3882946387407924951021328125 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082F00AtanValue.hi) = N3.frac (3882946387407924951021328125) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((162897341650051116093008782732623 : Int) * 4664500760413142761263333376 + (3882946387407924951021328125 : Int) * 2985280486664411367208533360640000) * (2985280486664411367208533360640000 : Int) = (2647983029591123084746658782732623 : Int) * 2985280486664411367208533360640000 * 4664500760413142761263333376 := rfl
  have hBridge77 : ((q11EdgeS004G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F00AtanValue.hi)) = N3.frac (2647983029591123084746658782732623) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2985280486664411367208533360640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (975281265590 : Int) * 2985280486664411367208533360640000 ≤ (2647983029580423289060241381399301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1996933034205133173105198760984576 rfl
  have hInt80 : (2647983029580423289060241381399301 : Int) * 1099511627776 < ((975281265590 : Int)+1) * 2985280486664411367208533360640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 988347452459278194103334599655423 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F00AtanValue.lo))) = N3.frac (975281265590) 1099511627776 := root129_rdn_cert (975281265590 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2985280486664411367208533360640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((975281265595 : Int)-1) * 2985280486664411367208533360640000 < (2647983029591123084746658782732623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1820360859590907898043810287976447 rfl
  have hInt84 : (2647983029591123084746658782732623 : Int) * 1099511627776 ≤ (975281265595 : Int) * 2985280486664411367208533360640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1164919627073503469164723072663552 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F00AtanValue.hi))) = N3.frac (975281265595) 1099511627776 := root129_rup_cert (975281265595 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082F00.g.lo = N3.frac (487640632795) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (975281265590 : Int) * 549755813888 = (487640632795 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F00AtanValue.lo))) = q11EdgeS004G006082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082F00.g.hi = N3.frac (975281265595) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (975281265595 : Int) * 1099511627776 = (975281265595 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F00AtanValue.hi))) = q11EdgeS004G006082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082F00.l.lo = N3.frac (2243401949793) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2243401949793 : Int) * 2199023255552 = (2243401949793 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.lo) = q11EdgeS004G006082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082F00.l.hi = N3.frac (2243401949795) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2243401949795 : Int) * 2199023255552 = (2243401949795 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F00LogValue.hi) = q11EdgeS004G006082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082F00.a.lo = N3.frac (1479854171337) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1479854171337 : Int) * 1099511627776 = (1479854171337 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G006082F00AtanValue.lo = q11EdgeS004G006082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082F00.a.hi = N3.frac (1479854171339) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1479854171339 : Int) * 1099511627776 = (1479854171339 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G006082F00AtanValue.hi = q11EdgeS004G006082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082F00_exact : edge (q11EdgeS004G006082X + frequencyEdge 0) q11EdgeS004G006082Y = q11EdgeS004G006082F00 := by
  rw [q11EdgeS004G006082F00U_exact]
  exact q11EdgeS004G006082F00AtU_exact

end Li2Lean.P0.Q11Data
end
