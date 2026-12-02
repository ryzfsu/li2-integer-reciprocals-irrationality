/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G023.Coordinates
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
def q11EdgeS003G023082P04U : Rat := ((8185043848330335240619 : Rat) / 5107705122938974405000)
def q11EdgeS003G023082P04LogArgument : Rat := ((69819024975111642348423912695018812627503161 : Rat) / 26088651622897043640572477753245104025000000)
def q11EdgeS003G023082P04AtanArgument : Rat := ((8185043848330335240619 : Rat) / 1680500573050000000000)
theorem q11EdgeS003G023082P04U_exact : q11EdgeS003G023082X - pinnedEdge 4 = q11EdgeS003G023082P04U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 32 - (24 : Int) * 5107705122938974405000) * (5107705122938974405000 : Int) = (8185043848330335240619 : Int) * 5107705122938974405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G023082X - pinnedEdge 4) = N3.frac (8185043848330335240619) (5107705122938974405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082P04U = N3.frac (8185043848330335240619) (5107705122938974405000) := rfl
  have hInt9 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8185043848330335240619 : Int) * 5107705122938974405000 = (8185043848330335240619 : Int) * 5107705122938974405000 := rfl
  have hBridge12 : (q11EdgeS003G023082X - pinnedEdge 4) = q11EdgeS003G023082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082P04LogArgument_exact : q11EdgeS003G023082P04U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082P04LogArgument := by
  have hBridge1 : q11EdgeS003G023082P04U = N3.frac (8185043848330335240619) (5107705122938974405000) := rfl
  have hInt2 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8185043848330335240619 : Int) * (8185043848330335240619 : Int) * (26088651622897043640572477753245104025000000 : Int) = (66994942799090263962121412695018812627503161 : Int) * 5107705122938974405000 * 5107705122938974405000 := rfl
  have hBridge6 : (q11EdgeS003G023082P04U * q11EdgeS003G023082P04U) = N3.frac (66994942799090263962121412695018812627503161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04U ^ 2) = (q11EdgeS003G023082P04U * q11EdgeS003G023082P04U) := pow_two q11EdgeS003G023082P04U
  have hBridge8 : (q11EdgeS003G023082P04U ^ 2) = N3.frac (66994942799090263962121412695018812627503161) (26088651622897043640572477753245104025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt10 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (336100114610000000 : Int) * (336100114610000000 : Int) * (1043546064915881745622899110129804161 : Int) = (112963287040855135452100000000000000 : Int) * 1021541024587794881 * 1021541024587794881 := rfl
  have hBridge14 : (q11EdgeS003G023082Y * q11EdgeS003G023082Y) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G023082Y ^ 2) = (q11EdgeS003G023082Y * q11EdgeS003G023082Y) := pow_two q11EdgeS003G023082Y
  have hBridge16 : (q11EdgeS003G023082Y ^ 2) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := hBridge15.trans hBridge14
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((66994942799090263962121412695018812627503161 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 26088651622897043640572477753245104025000000) * (26088651622897043640572477753245104025000000 : Int) = (69819024975111642348423912695018812627503161 : Int) * 26088651622897043640572477753245104025000000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082P04U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (69819024975111642348423912695018812627503161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082P04LogArgument = N3.frac (69819024975111642348423912695018812627503161) (26088651622897043640572477753245104025000000) := rfl
  have hInt23 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69819024975111642348423912695018812627503161 : Int) * 26088651622897043640572477753245104025000000 = (69819024975111642348423912695018812627503161 : Int) * 26088651622897043640572477753245104025000000 := rfl
  have hBridge26 : ((q11EdgeS003G023082P04U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082P04AtanArgument_exact : q11EdgeS003G023082P04U / q11EdgeS003G023082Y = q11EdgeS003G023082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G023082P04U = N3.frac (8185043848330335240619) (5107705122938974405000) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8185043848330335240619 : Int) * 1021541024587794881 * (1680500573050000000000 : Int) = (8185043848330335240619 : Int) * 5107705122938974405000 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082P04U / q11EdgeS003G023082Y) = N3.frac (8185043848330335240619) (1680500573050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082P04AtanArgument = N3.frac (8185043848330335240619) (1680500573050000000000) := rfl
  have hInt10 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8185043848330335240619 : Int) * 1680500573050000000000 = (8185043848330335240619 : Int) * 1680500573050000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082P04U / q11EdgeS003G023082Y) = q11EdgeS003G023082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082P04LogK : Int := 2
def q11EdgeS003G023082P04LogDown : Rat := ((735634318225 : Rat) / 1099511627776)
def q11EdgeS003G023082P04LogUp : Rat := ((367817159113 : Rat) / 549755813888)
def q11EdgeS003G023082P04LogY : Rat := ((-363877309551 : Rat) / 1835145946001)
theorem q11EdgeS003G023082P04LogK_exact : logRed q11EdgeS003G023082P04LogArgument = q11EdgeS003G023082P04LogK := by
  have hBridge1 : q11EdgeS003G023082P04LogArgument = N3.frac (69819024975111642348423912695018812627503161) (26088651622897043640572477753245104025000000) := rfl
  have hInt2 : (26088651622897043640572477753245104025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4009975158772039199372895926891356783746441 : Int) * 69819024975111642348423912695018812627503161 + (-10731583977845782246689162935136351429978926 : Int) * 26088651622897043640572477753245104025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082P04LogArgument.num = (69819024975111642348423912695018812627503161 : Int) ∧ q11EdgeS003G023082P04LogArgument.den = (26088651622897043640572477753245104025000000 : Nat) := N3.canonical hInt2 (4009975158772039199372895926891356783746441) (-10731583977845782246689162935136351429978926) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69819024975111642348423912695018812627503161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69819024975111642348423912695018812627503161 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69819024975111642348423912695018812627503161 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26088651622897043640572477753245104025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26088651622897043640572477753245104025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26088651622897043640572477753245104025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52177303245794087281144955506490208050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69819024975111642348423912695018812627503161 : Int) * 1 * (52177303245794087281144955506490208050000000 : Int) = (69819024975111642348423912695018812627503161 : Int) * 26088651622897043640572477753245104025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082P04LogArgument / pow2z (1 : Int)) = N3.frac (69819024975111642348423912695018812627503161) (52177303245794087281144955506490208050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (52177303245794087281144955506490208050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52177303245794087281144955506490208049999999 rfl
  have hInt41 : (4 : Int) * 52177303245794087281144955506490208050000000 < (69819024975111642348423912695018812627503161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 747861942158577920691916059095605682509482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G023082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G023082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69819024975111642348423912695018812627503161 : Int) - (Nat.log2 26088651622897043640572477753245104025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G023082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G023082P04LogDown_exact : rdn (q11EdgeS003G023082P04LogArgument / pow2z q11EdgeS003G023082P04LogK) = q11EdgeS003G023082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G023082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P04LogArgument = N3.frac (69819024975111642348423912695018812627503161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104354606491588174562289911012980416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69819024975111642348423912695018812627503161 : Int) * 1 * (104354606491588174562289911012980416100000000 : Int) = (69819024975111642348423912695018812627503161 : Int) * 26088651622897043640572477753245104025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P04LogArgument / pow2z q11EdgeS003G023082P04LogK) = N3.frac (69819024975111642348423912695018812627503161) (104354606491588174562289911012980416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104354606491588174562289911012980416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735634318225 : Int) * 104354606491588174562289911012980416100000000 ≤ (69819024975111642348423912695018812627503161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40573774241885112553278196008430675195399936 rfl
  have hInt18 : (69819024975111642348423912695018812627503161 : Int) * 1099511627776 < ((735634318225 : Int)+1) * 104354606491588174562289911012980416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63780832249703062009011715004549740904600063 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082P04LogArgument / pow2z q11EdgeS003G023082P04LogK)) = N3.frac (735634318225) 1099511627776 := root129_rdn_cert (735634318225 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P04LogDown = N3.frac (735634318225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735634318225 : Int) * 1099511627776 = (735634318225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082P04LogArgument / pow2z q11EdgeS003G023082P04LogK)) = q11EdgeS003G023082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P04LogUp_exact : rup (q11EdgeS003G023082P04LogArgument / pow2z q11EdgeS003G023082P04LogK) = q11EdgeS003G023082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G023082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P04LogArgument = N3.frac (69819024975111642348423912695018812627503161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104354606491588174562289911012980416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69819024975111642348423912695018812627503161 : Int) * 1 * (104354606491588174562289911012980416100000000 : Int) = (69819024975111642348423912695018812627503161 : Int) * 26088651622897043640572477753245104025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P04LogArgument / pow2z q11EdgeS003G023082P04LogK) = N3.frac (69819024975111642348423912695018812627503161) (104354606491588174562289911012980416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104354606491588174562289911012980416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735634318226 : Int)-1) * 104354606491588174562289911012980416100000000 < (69819024975111642348423912695018812627503161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40573774241885112553278196008430675195399935 rfl
  have hInt18 : (69819024975111642348423912695018812627503161 : Int) * 1099511627776 ≤ (735634318226 : Int) * 104354606491588174562289911012980416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63780832249703062009011715004549740904600064 rfl
  have hBridge19 : (rup (q11EdgeS003G023082P04LogArgument / pow2z q11EdgeS003G023082P04LogK)) = N3.frac (735634318226) 1099511627776 := root129_rup_cert (735634318226 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P04LogUp = N3.frac (367817159113) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735634318226 : Int) * 549755813888 = (367817159113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082P04LogArgument / pow2z q11EdgeS003G023082P04LogK)) = q11EdgeS003G023082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P04LogY_exact : logCoordinate q11EdgeS003G023082P04LogDown = q11EdgeS003G023082P04LogY := by
  have hBridge1 : q11EdgeS003G023082P04LogDown = N3.frac (735634318225) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735634318225 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-363877309551 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082P04LogDown - (1 : Rat)) = N3.frac (-363877309551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735634318225 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1835145946001 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082P04LogDown + (1 : Rat)) = N3.frac (1835145946001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-363877309551 : Int) * 1099511627776 * (1835145946001 : Int) = (-363877309551 : Int) * 1099511627776 * (1835145946001 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082P04LogDown - (1 : Rat)) / (q11EdgeS003G023082P04LogDown + (1 : Rat))) = N3.frac (-363877309551) (1835145946001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082P04LogDown = ((q11EdgeS003G023082P04LogDown - (1 : Rat)) / (q11EdgeS003G023082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082P04LogDown = N3.frac (-363877309551) (1835145946001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt23 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-363877309551 : Int) * 1835145946001 = (-363877309551 : Int) * 1835145946001 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082P04LogDown = q11EdgeS003G023082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082P04LogH0 : Rat := ((24146807090552300133235574946582496164713444480939179381365126299929864984386784792323725924725802916788632874791876215965716 : Rat) / 23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055)
def q11EdgeS003G023082P04LogH1 : Rat := ((7246749636549524267839325274838459603412929409022726422952798456651628334250416242142817287991244183 : Rat) / 21225054470110559948624563918786500607756423691495463994531800427315260539867398092021660344568720165)
def q11EdgeS003G023082P04LogH2 : Rat := ((432333319757297787423305104207479878531658325068148133783313452551965039776 : Rat) / 2100807897719475470325687708899240696599284606923007852144031589003862180055)
def q11EdgeS003G023082P04LogH3 : Rat := ((128697692498141849414779930738945850715296971751671 : Rat) / 873319504701824150294799892738555540990844143368077)
def q11EdgeS003G023082P04LogH4 : Rat := ((38237027342017625769206420 : Rat) / 333408303669266615581308099)
def q11EdgeS003G023082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P04LogP1 : Rat := ((132406696406074275821601 : Rat) / 3367760643123905207892001)
def q11EdgeS003G023082P04LogP2 : Rat := ((17531533253170322549158065164629686503578203201 : Rat) / 11341811749374339614218180425176045986894079784001)
def q11EdgeS003G023082P04LogP3 : Rat := ((2321292400985518603811772423204816202295153151203752727675109603144801 : Rat) / 38196507231263190369557958343622558119986992853145597311709665254615676001)
def q11EdgeS003G023082P04LogP4 : Rat := ((307354658207016792877629702944444238261413796097635169983378414342371322440656511147646646401 : Rat) / 128636693758245817870451902538100003683372264796942206027465457135244003271923624800131274815568001)
def q11EdgeS003G023082P04LogP5 : Rat := ((40695814918209197813253319896487182531114585928894764596058377913907704557759709854934504802312561204885066604708001 : Rat) / 433217594500602778426109105481456670356804220759893092518191224158085282291344860954792008738896741936523380253242679460001)
def q11EdgeS003G023082P04LogP6 : Rat := ((5388398410873113691145003631488952246169648093641832789609282441105832765389347241461470853183158975043746423620956935502984700268973329601 : Rat) / 1458973164667941193068969505462179702615602493532106932116990138915972457252546130030054678475920139536025280614569212007994398869641795446207352001)
theorem q11EdgeS003G023082P04LogH6_exact : hsum (q11EdgeS003G023082P04LogY ^ 2) 6 0 = q11EdgeS003G023082P04LogH6 := by
  have hBridge1 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt2 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge6 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge8 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082P04LogH5_exact : hsum (q11EdgeS003G023082P04LogY ^ 2) 5 1 = q11EdgeS003G023082P04LogH5 := by
  have hBridge1 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt2 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge6 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge8 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132406696406074275821601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3367760643123905207892001 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH6)) = q11EdgeS003G023082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P04LogY ^ 2) 5 0 q11EdgeS003G023082P04LogH6 q11EdgeS003G023082P04LogH5 q11EdgeS003G023082P04LogH6_exact hBridge32
theorem q11EdgeS003G023082P04LogH4_exact : hsum (q11EdgeS003G023082P04LogY ^ 2) 4 2 = q11EdgeS003G023082P04LogH4 := by
  have hBridge1 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt2 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge6 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge8 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P04LogH4 = N3.frac (38237027342017625769206420) (333408303669266615581308099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37045367074362957286812011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132406696406074275821601 : Int) * (1 : Int) * (37045367074362957286812011 : Int) = (132406696406074275821601 : Int) * 3367760643123905207892001 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH5) = N3.frac (132406696406074275821601) (37045367074362957286812011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37045367074362957286812011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333408303669266615581308099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37045367074362957286812011 + (132406696406074275821601 : Int) * 9) * (333408303669266615581308099 : Int) = (38237027342017625769206420 : Int) * 9 * 37045367074362957286812011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH5)) = N3.frac (38237027342017625769206420) (333408303669266615581308099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333408303669266615581308099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333408303669266615581308099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38237027342017625769206420 : Int) * 333408303669266615581308099 = (38237027342017625769206420 : Int) * 333408303669266615581308099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH5)) = q11EdgeS003G023082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P04LogY ^ 2) 4 1 q11EdgeS003G023082P04LogH5 q11EdgeS003G023082P04LogH4 q11EdgeS003G023082P04LogH5_exact hBridge32
theorem q11EdgeS003G023082P04LogH3_exact : hsum (q11EdgeS003G023082P04LogY ^ 2) 3 3 = q11EdgeS003G023082P04LogH3 := by
  have hBridge1 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt2 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge6 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge8 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P04LogH3 = N3.frac (128697692498141849414779930738945850715296971751671) (873319504701824150294799892738555540990844143368077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P04LogH4 = N3.frac (38237027342017625769206420) (333408303669266615581308099) := rfl
  have hInt19 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333408303669266615581308099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124759929243117735756399984676936505855834877624011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132406696406074275821601 : Int) * (38237027342017625769206420 : Int) * (124759929243117735756399984676936505855834877624011 : Int) = (562537607860587665482849437429906408494584875380 : Int) * 3367760643123905207892001 * 333408303669266615581308099 := rfl
  have hBridge23 : ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH4) = N3.frac (562537607860587665482849437429906408494584875380) (124759929243117735756399984676936505855834877624011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124759929243117735756399984676936505855834877624011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (873319504701824150294799892738555540990844143368077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124759929243117735756399984676936505855834877624011 + (562537607860587665482849437429906408494584875380 : Int) * 7) * (873319504701824150294799892738555540990844143368077 : Int) = (128697692498141849414779930738945850715296971751671 : Int) * 7 * 124759929243117735756399984676936505855834877624011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH4)) = N3.frac (128697692498141849414779930738945850715296971751671) (873319504701824150294799892738555540990844143368077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (873319504701824150294799892738555540990844143368077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (873319504701824150294799892738555540990844143368077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128697692498141849414779930738945850715296971751671 : Int) * 873319504701824150294799892738555540990844143368077 = (128697692498141849414779930738945850715296971751671 : Int) * 873319504701824150294799892738555540990844143368077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH4)) = q11EdgeS003G023082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P04LogY ^ 2) 3 2 q11EdgeS003G023082P04LogH4 q11EdgeS003G023082P04LogH3 q11EdgeS003G023082P04LogH4_exact hBridge32
theorem q11EdgeS003G023082P04LogH2_exact : hsum (q11EdgeS003G023082P04LogY ^ 2) 2 4 = q11EdgeS003G023082P04LogH2 := by
  have hBridge1 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt2 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge6 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge8 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P04LogH2 = N3.frac (432333319757297787423305104207479878531658325068148133783313452551965039776) (2100807897719475470325687708899240696599284606923007852144031589003862180055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P04LogH3 = N3.frac (128697692498141849414779930738945850715296971751671) (873319504701824150294799892738555540990844143368077) := rfl
  have hInt19 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (873319504701824150294799892738555540990844143368077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (420161579543895094065137541779848139319856921384601570428806317800772436011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132406696406074275821601 : Int) * (128697692498141849414779930738945850715296971751671 : Int) * (420161579543895094065137541779848139319856921384601570428806317800772436011 : Int) = (2434348042680538671633512485526347842360280736709312670901426950238520753 : Int) * 3367760643123905207892001 * 873319504701824150294799892738555540990844143368077 := rfl
  have hBridge23 : ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH3) = N3.frac (2434348042680538671633512485526347842360280736709312670901426950238520753) (420161579543895094065137541779848139319856921384601570428806317800772436011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (420161579543895094065137541779848139319856921384601570428806317800772436011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2100807897719475470325687708899240696599284606923007852144031589003862180055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 420161579543895094065137541779848139319856921384601570428806317800772436011 + (2434348042680538671633512485526347842360280736709312670901426950238520753 : Int) * 5) * (2100807897719475470325687708899240696599284606923007852144031589003862180055 : Int) = (432333319757297787423305104207479878531658325068148133783313452551965039776 : Int) * 5 * 420161579543895094065137541779848139319856921384601570428806317800772436011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH3)) = N3.frac (432333319757297787423305104207479878531658325068148133783313452551965039776) (2100807897719475470325687708899240696599284606923007852144031589003862180055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2100807897719475470325687708899240696599284606923007852144031589003862180055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2100807897719475470325687708899240696599284606923007852144031589003862180055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (432333319757297787423305104207479878531658325068148133783313452551965039776 : Int) * 2100807897719475470325687708899240696599284606923007852144031589003862180055 = (432333319757297787423305104207479878531658325068148133783313452551965039776 : Int) * 2100807897719475470325687708899240696599284606923007852144031589003862180055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH3)) = q11EdgeS003G023082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P04LogY ^ 2) 2 3 q11EdgeS003G023082P04LogH3 q11EdgeS003G023082P04LogH2 q11EdgeS003G023082P04LogH3_exact hBridge32
theorem q11EdgeS003G023082P04LogH1_exact : hsum (q11EdgeS003G023082P04LogY ^ 2) 1 5 = q11EdgeS003G023082P04LogH1 := by
  have hBridge1 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt2 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge6 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge8 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P04LogH1 = N3.frac (7246749636549524267839325274838459603412929409022726422952798456651628334250416242142817287991244183) (21225054470110559948624563918786500607756423691495463994531800427315260539867398092021660344568720165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P04LogH2 = N3.frac (432333319757297787423305104207479878531658325068148133783313452551965039776) (2100807897719475470325687708899240696599284606923007852144031589003862180055) := rfl
  have hInt19 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2100807897719475470325687708899240696599284606923007852144031589003862180055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7075018156703519982874854639595500202585474563831821331510600142438420179955799364007220114856240055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132406696406074275821601 : Int) * (432333319757297787423305104207479878531658325068148133783313452551965039776 : Int) * (7075018156703519982874854639595500202585474563831821331510600142438420179955799364007220114856240055 : Int) = (57243826615334761654823545080986466942484948396968363814066104737736051431538959378532391045001376 : Int) * 3367760643123905207892001 * 2100807897719475470325687708899240696599284606923007852144031589003862180055 := rfl
  have hBridge23 : ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH2) = N3.frac (57243826615334761654823545080986466942484948396968363814066104737736051431538959378532391045001376) (7075018156703519982874854639595500202585474563831821331510600142438420179955799364007220114856240055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7075018156703519982874854639595500202585474563831821331510600142438420179955799364007220114856240055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21225054470110559948624563918786500607756423691495463994531800427315260539867398092021660344568720165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7075018156703519982874854639595500202585474563831821331510600142438420179955799364007220114856240055 + (57243826615334761654823545080986466942484948396968363814066104737736051431538959378532391045001376 : Int) * 3) * (21225054470110559948624563918786500607756423691495463994531800427315260539867398092021660344568720165 : Int) = (7246749636549524267839325274838459603412929409022726422952798456651628334250416242142817287991244183 : Int) * 3 * 7075018156703519982874854639595500202585474563831821331510600142438420179955799364007220114856240055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH2)) = N3.frac (7246749636549524267839325274838459603412929409022726422952798456651628334250416242142817287991244183) (21225054470110559948624563918786500607756423691495463994531800427315260539867398092021660344568720165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21225054470110559948624563918786500607756423691495463994531800427315260539867398092021660344568720165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21225054470110559948624563918786500607756423691495463994531800427315260539867398092021660344568720165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7246749636549524267839325274838459603412929409022726422952798456651628334250416242142817287991244183 : Int) * 21225054470110559948624563918786500607756423691495463994531800427315260539867398092021660344568720165 = (7246749636549524267839325274838459603412929409022726422952798456651628334250416242142817287991244183 : Int) * 21225054470110559948624563918786500607756423691495463994531800427315260539867398092021660344568720165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH2)) = q11EdgeS003G023082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P04LogY ^ 2) 1 4 q11EdgeS003G023082P04LogH2 q11EdgeS003G023082P04LogH1 q11EdgeS003G023082P04LogH2_exact hBridge32
theorem q11EdgeS003G023082P04LogH0_exact : hsum (q11EdgeS003G023082P04LogY ^ 2) 0 6 = q11EdgeS003G023082P04LogH0 := by
  have hBridge1 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt2 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge6 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge8 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P04LogH0 = N3.frac (24146807090552300133235574946582496164713444480939179381365126299929864984386784792323725924725802916788632874791876215965716) (23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P04LogH1 = N3.frac (7246749636549524267839325274838459603412929409022726422952798456651628334250416242142817287991244183) (21225054470110559948624563918786500607756423691495463994531800427315260539867398092021660344568720165) := rfl
  have hInt19 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21225054470110559948624563918786500607756423691495463994531800427315260539867398092021660344568720165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132406696406074275821601 : Int) * (7246749636549524267839325274838459603412929409022726422952798456651628334250416242142817287991244183 : Int) * (23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055 : Int) = (319839393019147319799574145102379295089212339145059292864608971235174458362817439810165444086482110279846960863528845665661 : Int) * 3367760643123905207892001 * 21225054470110559948624563918786500607756423691495463994531800427315260539867398092021660344568720165 := rfl
  have hBridge23 : ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH1) = N3.frac (319839393019147319799574145102379295089212339145059292864608971235174458362817439810165444086482110279846960863528845665661) (23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055 + (319839393019147319799574145102379295089212339145059292864608971235174458362817439810165444086482110279846960863528845665661 : Int) * 1) * (23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055 : Int) = (24146807090552300133235574946582496164713444480939179381365126299929864984386784792323725924725802916788632874791876215965716 : Int) * 1 * 23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH1)) = N3.frac (24146807090552300133235574946582496164713444480939179381365126299929864984386784792323725924725802916788632874791876215965716) (23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24146807090552300133235574946582496164713444480939179381365126299929864984386784792323725924725802916788632874791876215965716 : Int) * 23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055 = (24146807090552300133235574946582496164713444480939179381365126299929864984386784792323725924725802916788632874791876215965716 : Int) * 23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P04LogY ^ 2) * q11EdgeS003G023082P04LogH1)) = q11EdgeS003G023082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P04LogY ^ 2) 0 5 q11EdgeS003G023082P04LogH1 q11EdgeS003G023082P04LogH0 q11EdgeS003G023082P04LogH1_exact hBridge32
theorem q11EdgeS003G023082P04LogP0_exact : (q11EdgeS003G023082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P04LogP0 := by
  have hBridge1 : q11EdgeS003G023082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082P04LogP1_exact : (q11EdgeS003G023082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P04LogP1 := by
  have hBridge1 : q11EdgeS003G023082P04LogP1 = N3.frac (132406696406074275821601) (3367760643123905207892001) := rfl
  have hBridge2 : q11EdgeS003G023082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt4 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge8 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge10 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132406696406074275821601 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1 * 3367760643123905207892001 := rfl
  have hBridge15 : (q11EdgeS003G023082P04LogP0 * (q11EdgeS003G023082P04LogY ^ 2)) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132406696406074275821601 : Int) * 3367760643123905207892001 = (132406696406074275821601 : Int) * 3367760643123905207892001 := rfl
  have hBridge19 : (q11EdgeS003G023082P04LogP0 * (q11EdgeS003G023082P04LogY ^ 2)) = q11EdgeS003G023082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P04LogY ^ 2) 0 q11EdgeS003G023082P04LogP0 q11EdgeS003G023082P04LogP1 q11EdgeS003G023082P04LogP0_exact hBridge19
theorem q11EdgeS003G023082P04LogP2_exact : (q11EdgeS003G023082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P04LogP2 := by
  have hBridge1 : q11EdgeS003G023082P04LogP2 = N3.frac (17531533253170322549158065164629686503578203201) (11341811749374339614218180425176045986894079784001) := rfl
  have hBridge2 : q11EdgeS003G023082P04LogP1 = N3.frac (132406696406074275821601) (3367760643123905207892001) := rfl
  have hBridge3 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt4 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge8 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge10 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge9.trans hBridge8
  have hInt11 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11341811749374339614218180425176045986894079784001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132406696406074275821601 : Int) * (132406696406074275821601 : Int) * (11341811749374339614218180425176045986894079784001 : Int) = (17531533253170322549158065164629686503578203201 : Int) * 3367760643123905207892001 * 3367760643123905207892001 := rfl
  have hBridge15 : (q11EdgeS003G023082P04LogP1 * (q11EdgeS003G023082P04LogY ^ 2)) = N3.frac (17531533253170322549158065164629686503578203201) (11341811749374339614218180425176045986894079784001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11341811749374339614218180425176045986894079784001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11341811749374339614218180425176045986894079784001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17531533253170322549158065164629686503578203201 : Int) * 11341811749374339614218180425176045986894079784001 = (17531533253170322549158065164629686503578203201 : Int) * 11341811749374339614218180425176045986894079784001 := rfl
  have hBridge19 : (q11EdgeS003G023082P04LogP1 * (q11EdgeS003G023082P04LogY ^ 2)) = q11EdgeS003G023082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P04LogY ^ 2) 1 q11EdgeS003G023082P04LogP1 q11EdgeS003G023082P04LogP2 q11EdgeS003G023082P04LogP1_exact hBridge19
theorem q11EdgeS003G023082P04LogP3_exact : (q11EdgeS003G023082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P04LogP3 := by
  have hBridge1 : q11EdgeS003G023082P04LogP3 = N3.frac (2321292400985518603811772423204816202295153151203752727675109603144801) (38196507231263190369557958343622558119986992853145597311709665254615676001) := rfl
  have hBridge2 : q11EdgeS003G023082P04LogP2 = N3.frac (17531533253170322549158065164629686503578203201) (11341811749374339614218180425176045986894079784001) := rfl
  have hBridge3 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt4 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge8 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge10 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge9.trans hBridge8
  have hInt11 : (11341811749374339614218180425176045986894079784001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38196507231263190369557958343622558119986992853145597311709665254615676001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17531533253170322549158065164629686503578203201 : Int) * (132406696406074275821601 : Int) * (38196507231263190369557958343622558119986992853145597311709665254615676001 : Int) = (2321292400985518603811772423204816202295153151203752727675109603144801 : Int) * 11341811749374339614218180425176045986894079784001 * 3367760643123905207892001 := rfl
  have hBridge15 : (q11EdgeS003G023082P04LogP2 * (q11EdgeS003G023082P04LogY ^ 2)) = N3.frac (2321292400985518603811772423204816202295153151203752727675109603144801) (38196507231263190369557958343622558119986992853145597311709665254615676001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38196507231263190369557958343622558119986992853145597311709665254615676001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38196507231263190369557958343622558119986992853145597311709665254615676001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2321292400985518603811772423204816202295153151203752727675109603144801 : Int) * 38196507231263190369557958343622558119986992853145597311709665254615676001 = (2321292400985518603811772423204816202295153151203752727675109603144801 : Int) * 38196507231263190369557958343622558119986992853145597311709665254615676001 := rfl
  have hBridge19 : (q11EdgeS003G023082P04LogP2 * (q11EdgeS003G023082P04LogY ^ 2)) = q11EdgeS003G023082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P04LogY ^ 2) 2 q11EdgeS003G023082P04LogP2 q11EdgeS003G023082P04LogP3 q11EdgeS003G023082P04LogP2_exact hBridge19
theorem q11EdgeS003G023082P04LogP4_exact : (q11EdgeS003G023082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P04LogP4 := by
  have hBridge1 : q11EdgeS003G023082P04LogP4 = N3.frac (307354658207016792877629702944444238261413796097635169983378414342371322440656511147646646401) (128636693758245817870451902538100003683372264796942206027465457135244003271923624800131274815568001) := rfl
  have hBridge2 : q11EdgeS003G023082P04LogP3 = N3.frac (2321292400985518603811772423204816202295153151203752727675109603144801) (38196507231263190369557958343622558119986992853145597311709665254615676001) := rfl
  have hBridge3 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt4 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge8 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge10 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge9.trans hBridge8
  have hInt11 : (38196507231263190369557958343622558119986992853145597311709665254615676001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128636693758245817870451902538100003683372264796942206027465457135244003271923624800131274815568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2321292400985518603811772423204816202295153151203752727675109603144801 : Int) * (132406696406074275821601 : Int) * (128636693758245817870451902538100003683372264796942206027465457135244003271923624800131274815568001 : Int) = (307354658207016792877629702944444238261413796097635169983378414342371322440656511147646646401 : Int) * 38196507231263190369557958343622558119986992853145597311709665254615676001 * 3367760643123905207892001 := rfl
  have hBridge15 : (q11EdgeS003G023082P04LogP3 * (q11EdgeS003G023082P04LogY ^ 2)) = N3.frac (307354658207016792877629702944444238261413796097635169983378414342371322440656511147646646401) (128636693758245817870451902538100003683372264796942206027465457135244003271923624800131274815568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128636693758245817870451902538100003683372264796942206027465457135244003271923624800131274815568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128636693758245817870451902538100003683372264796942206027465457135244003271923624800131274815568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (307354658207016792877629702944444238261413796097635169983378414342371322440656511147646646401 : Int) * 128636693758245817870451902538100003683372264796942206027465457135244003271923624800131274815568001 = (307354658207016792877629702944444238261413796097635169983378414342371322440656511147646646401 : Int) * 128636693758245817870451902538100003683372264796942206027465457135244003271923624800131274815568001 := rfl
  have hBridge19 : (q11EdgeS003G023082P04LogP3 * (q11EdgeS003G023082P04LogY ^ 2)) = q11EdgeS003G023082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P04LogY ^ 2) 3 q11EdgeS003G023082P04LogP3 q11EdgeS003G023082P04LogP4 q11EdgeS003G023082P04LogP3_exact hBridge19
theorem q11EdgeS003G023082P04LogP5_exact : (q11EdgeS003G023082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P04LogP5 := by
  have hBridge1 : q11EdgeS003G023082P04LogP5 = N3.frac (40695814918209197813253319896487182531114585928894764596058377913907704557759709854934504802312561204885066604708001) (433217594500602778426109105481456670356804220759893092518191224158085282291344860954792008738896741936523380253242679460001) := rfl
  have hBridge2 : q11EdgeS003G023082P04LogP4 = N3.frac (307354658207016792877629702944444238261413796097635169983378414342371322440656511147646646401) (128636693758245817870451902538100003683372264796942206027465457135244003271923624800131274815568001) := rfl
  have hBridge3 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt4 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge8 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge10 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge9.trans hBridge8
  have hInt11 : (128636693758245817870451902538100003683372264796942206027465457135244003271923624800131274815568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (433217594500602778426109105481456670356804220759893092518191224158085282291344860954792008738896741936523380253242679460001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (307354658207016792877629702944444238261413796097635169983378414342371322440656511147646646401 : Int) * (132406696406074275821601 : Int) * (433217594500602778426109105481456670356804220759893092518191224158085282291344860954792008738896741936523380253242679460001 : Int) = (40695814918209197813253319896487182531114585928894764596058377913907704557759709854934504802312561204885066604708001 : Int) * 128636693758245817870451902538100003683372264796942206027465457135244003271923624800131274815568001 * 3367760643123905207892001 := rfl
  have hBridge15 : (q11EdgeS003G023082P04LogP4 * (q11EdgeS003G023082P04LogY ^ 2)) = N3.frac (40695814918209197813253319896487182531114585928894764596058377913907704557759709854934504802312561204885066604708001) (433217594500602778426109105481456670356804220759893092518191224158085282291344860954792008738896741936523380253242679460001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (433217594500602778426109105481456670356804220759893092518191224158085282291344860954792008738896741936523380253242679460001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (433217594500602778426109105481456670356804220759893092518191224158085282291344860954792008738896741936523380253242679460001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40695814918209197813253319896487182531114585928894764596058377913907704557759709854934504802312561204885066604708001 : Int) * 433217594500602778426109105481456670356804220759893092518191224158085282291344860954792008738896741936523380253242679460001 = (40695814918209197813253319896487182531114585928894764596058377913907704557759709854934504802312561204885066604708001 : Int) * 433217594500602778426109105481456670356804220759893092518191224158085282291344860954792008738896741936523380253242679460001 := rfl
  have hBridge19 : (q11EdgeS003G023082P04LogP4 * (q11EdgeS003G023082P04LogY ^ 2)) = q11EdgeS003G023082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P04LogY ^ 2) 4 q11EdgeS003G023082P04LogP4 q11EdgeS003G023082P04LogP5 q11EdgeS003G023082P04LogP4_exact hBridge19
theorem q11EdgeS003G023082P04LogP6_exact : (q11EdgeS003G023082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P04LogP6 := by
  have hBridge1 : q11EdgeS003G023082P04LogP6 = N3.frac (5388398410873113691145003631488952246169648093641832789609282441105832765389347241461470853183158975043746423620956935502984700268973329601) (1458973164667941193068969505462179702615602493532106932116990138915972457252546130030054678475920139536025280614569212007994398869641795446207352001) := rfl
  have hBridge2 : q11EdgeS003G023082P04LogP5 = N3.frac (40695814918209197813253319896487182531114585928894764596058377913907704557759709854934504802312561204885066604708001) (433217594500602778426109105481456670356804220759893092518191224158085282291344860954792008738896741936523380253242679460001) := rfl
  have hBridge3 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hInt4 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge8 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge10 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge9.trans hBridge8
  have hInt11 : (433217594500602778426109105481456670356804220759893092518191224158085282291344860954792008738896741936523380253242679460001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1458973164667941193068969505462179702615602493532106932116990138915972457252546130030054678475920139536025280614569212007994398869641795446207352001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40695814918209197813253319896487182531114585928894764596058377913907704557759709854934504802312561204885066604708001 : Int) * (132406696406074275821601 : Int) * (1458973164667941193068969505462179702615602493532106932116990138915972457252546130030054678475920139536025280614569212007994398869641795446207352001 : Int) = (5388398410873113691145003631488952246169648093641832789609282441105832765389347241461470853183158975043746423620956935502984700268973329601 : Int) * 433217594500602778426109105481456670356804220759893092518191224158085282291344860954792008738896741936523380253242679460001 * 3367760643123905207892001 := rfl
  have hBridge15 : (q11EdgeS003G023082P04LogP5 * (q11EdgeS003G023082P04LogY ^ 2)) = N3.frac (5388398410873113691145003631488952246169648093641832789609282441105832765389347241461470853183158975043746423620956935502984700268973329601) (1458973164667941193068969505462179702615602493532106932116990138915972457252546130030054678475920139536025280614569212007994398869641795446207352001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1458973164667941193068969505462179702615602493532106932116990138915972457252546130030054678475920139536025280614569212007994398869641795446207352001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1458973164667941193068969505462179702615602493532106932116990138915972457252546130030054678475920139536025280614569212007994398869641795446207352001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5388398410873113691145003631488952246169648093641832789609282441105832765389347241461470853183158975043746423620956935502984700268973329601 : Int) * 1458973164667941193068969505462179702615602493532106932116990138915972457252546130030054678475920139536025280614569212007994398869641795446207352001 = (5388398410873113691145003631488952246169648093641832789609282441105832765389347241461470853183158975043746423620956935502984700268973329601 : Int) * 1458973164667941193068969505462179702615602493532106932116990138915972457252546130030054678475920139536025280614569212007994398869641795446207352001 := rfl
  have hBridge19 : (q11EdgeS003G023082P04LogP5 * (q11EdgeS003G023082P04LogY ^ 2)) = q11EdgeS003G023082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P04LogY ^ 2) 5 q11EdgeS003G023082P04LogP5 q11EdgeS003G023082P04LogP6 q11EdgeS003G023082P04LogP5_exact hBridge19
def q11EdgeS003G023082P04LogPositive : QI := ⟨((541182987301 : Rat) / 549755813888), ((541182988979 : Rat) / 549755813888)⟩
theorem q11EdgeS003G023082P04LogPositive_exact : logPos q11EdgeS003G023082P04LogArgument q11EdgeS003G023082P04LogK = q11EdgeS003G023082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082P04LogArgument q11EdgeS003G023082P04LogK q11EdgeS003G023082P04LogDown q11EdgeS003G023082P04LogUp q11EdgeS003G023082P04LogY q11EdgeS003G023082P04LogH0 q11EdgeS003G023082P04LogP6 q11EdgeS003G023082P04LogPositive
    q11EdgeS003G023082P04LogDown_exact q11EdgeS003G023082P04LogUp_exact q11EdgeS003G023082P04LogY_exact q11EdgeS003G023082P04LogH0_exact q11EdgeS003G023082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P04LogDown = N3.frac (735634318225) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082P04LogUp = N3.frac (367817159113) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G023082P04LogY = N3.frac (-363877309551) (1835145946001) := rfl
  have hBridge7 : q11EdgeS003G023082P04LogH0 = N3.frac (24146807090552300133235574946582496164713444480939179381365126299929864984386784792323725924725802916788632874791876215965716) (23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055) := rfl
  have hBridge8 : q11EdgeS003G023082P04LogP6 = N3.frac (5388398410873113691145003631488952246169648093641832789609282441105832765389347241461470853183158975043746423620956935502984700268973329601) (1458973164667941193068969505462179702615602493532106932116990138915972457252546130030054678475920139536025280614569212007994398869641795446207352001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735634318225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735634318224 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1835145946001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1835145946000 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-363877309551 : Int) * 1 < (0 : Int) * 1835145946001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363877309550 rfl
  have hBridge16 : q11EdgeS003G023082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G023082P04LogY) = N3.frac (363877309551) (1835145946001) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-363877309551) (1835145946001))
  have hInt18 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-363877309551 : Int) * (24146807090552300133235574946582496164713444480939179381365126299929864984386784792323725924725802916788632874791876215965716 : Int) * (43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055 : Int) = (-8786475198357181003136419848043059246485704320602158294956914743595790750513345871789999666913134712749316059418738566537031369335353516 : Int) * 1835145946001 * 23826967697533152813436000801480116869624232141794120088500517328694690526023967352513560480639320806508785913928347370300055 := rfl
  have hBridge22 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogH0) = N3.frac (-8786475198357181003136419848043059246485704320602158294956914743595790750513345871789999666913134712749316059418738566537031369335353516) (43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8786475198357181003136419848043059246485704320602158294956914743595790750513345871789999666913134712749316059418738566537031369335353516 : Int) * (43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055 : Int) = (-17572950396714362006272839696086118492971408641204316589913829487191581501026691743579999333826269425498632118837477133074062738670707032 : Int) * 1 * 43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogH0)) = N3.frac (-17572950396714362006272839696086118492971408641204316589913829487191581501026691743579999333826269425498632118837477133074062738670707032) (43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1458973164667941193068969505462179702615602493532106932116990138915972457252546130030054678475920139536025280614569212007994398869641795446207352001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2677428688464621689791590627539612907083970692055552859806523758085740679713584301159896247493448357367767034812875103233500009888338117784138324895476345298001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (363877309551 : Int) * (5388398410873113691145003631488952246169648093641832789609282441105832765389347241461470853183158975043746423620956935502984700268973329601 : Int) * (2677428688464621689791590627539612907083970692055552859806523758085740679713584301159896247493448357367767034812875103233500009888338117784138324895476345298001 : Int) = (1960715916537392474775986694042324607516129793430846224907638723165256035923217865219103571283492412062037201154672125110859905664190161216186228319151 : Int) * 1835145946001 * 1458973164667941193068969505462179702615602493532106932116990138915972457252546130030054678475920139536025280614569212007994398869641795446207352001 := rfl
  have hBridge32 : ((-q11EdgeS003G023082P04LogY) * q11EdgeS003G023082P04LogP6) = N3.frac (1960715916537392474775986694042324607516129793430846224907638723165256035923217865219103571283492412062037201154672125110859905664190161216186228319151) (2677428688464621689791590627539612907083970692055552859806523758085740679713584301159896247493448357367767034812875103233500009888338117784138324895476345298001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1835145946001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-363877309551 : Int) * (-363877309551 : Int) * (3367760643123905207892001 : Int) = (132406696406074275821601 : Int) * 1835145946001 * 1835145946001 := rfl
  have hBridge37 : (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) = N3.frac (132406696406074275821601) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G023082P04LogY ^ 2) = (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogY) := pow_two q11EdgeS003G023082P04LogY
  have hBridge39 : (q11EdgeS003G023082P04LogY ^ 2) = N3.frac (132406696406074275821601) (3367760643123905207892001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3367760643123905207892001 - (132406696406074275821601 : Int) * 1) * (3367760643123905207892001 : Int) = (3235353946717830932070400 : Int) * 1 * 3367760643123905207892001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G023082P04LogY ^ 2)) = N3.frac (3235353946717830932070400) (3367760643123905207892001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2677428688464621689791590627539612907083970692055552859806523758085740679713584301159896247493448357367767034812875103233500009888338117784138324895476345298001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3367760643123905207892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2572163046078110248733780892071082859860986754249821872479140176386963287494766130991895260059541978022131871085255649673295213910245648988965515003995514470400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3235353946717830932070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1960715916537392474775986694042324607516129793430846224907638723165256035923217865219103571283492412062037201154672125110859905664190161216186228319151 : Int) * 3367760643123905207892001 * (2572163046078110248733780892071082859860986754249821872479140176386963287494766130991895260059541978022131871085255649673295213910245648988965515003995514470400 : Int) = (1960715916537392474775986694042324607516129793430846224907638723165256035923217865219103571283492412062037201154672125110859905664190161216186228319151 : Int) * 2677428688464621689791590627539612907083970692055552859806523758085740679713584301159896247493448357367767034812875103233500009888338117784138324895476345298001 * (3235353946717830932070400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G023082P04LogY) * q11EdgeS003G023082P04LogP6) / ((1 : Rat) - (q11EdgeS003G023082P04LogY ^ 2))) = N3.frac (1960715916537392474775986694042324607516129793430846224907638723165256035923217865219103571283492412062037201154672125110859905664190161216186228319151) (2572163046078110248733780892071082859860986754249821872479140176386963287494766130991895260059541978022131871085255649673295213910245648988965515003995514470400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2572163046078110248733780892071082859860986754249821872479140176386963287494766130991895260059541978022131871085255649673295213910245648988965515003995514470400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1286081523039055124366890446035541429930493377124910936239570088193481643747383065495947630029770989011065935542627824836647606955122824494482757501997757235200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1960715916537392474775986694042324607516129793430846224907638723165256035923217865219103571283492412062037201154672125110859905664190161216186228319151 : Int) * (1286081523039055124366890446035541429930493377124910936239570088193481643747383065495947630029770989011065935542627824836647606955122824494482757501997757235200 : Int) = (1960715916537392474775986694042324607516129793430846224907638723165256035923217865219103571283492412062037201154672125110859905664190161216186228319151 : Int) * 1 * 2572163046078110248733780892071082859860986754249821872479140176386963287494766130991895260059541978022131871085255649673295213910245648988965515003995514470400 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G023082P04LogY) * q11EdgeS003G023082P04LogP6) / ((1 : Rat) - (q11EdgeS003G023082P04LogY ^ 2)))) = N3.frac (1960715916537392474775986694042324607516129793430846224907638723165256035923217865219103571283492412062037201154672125110859905664190161216186228319151) (1286081523039055124366890446035541429930493377124910936239570088193481643747383065495947630029770989011065935542627824836647606955122824494482757501997757235200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G023082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G023082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G023082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G023082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367817159113 : Int) * 1099511627776 - (735634318225 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G023082P04LogUp - q11EdgeS003G023082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735634318225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735634318225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735634318225 : Int) = (1 : Int) * 1099511627776 * (735634318225 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G023082P04LogUp - q11EdgeS003G023082P04LogDown) / q11EdgeS003G023082P04LogDown) = N3.frac (1) (735634318225) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1286081523039055124366890446035541429930493377124910936239570088193481643747383065495947630029770989011065935542627824836647606955122824494482757501997757235200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17572950396714362006272839696086118492971408641204316589913829487191581501026691743579999333826269425498632118837477133074062738670707032 : Int) * 1286081523039055124366890446035541429930493377124910936239570088193481643747383065495947630029770989011065935542627824836647606955122824494482757501997757235200 - (1960715916537392474775986694042324607516129793430846224907638723165256035923217865219103571283492412062037201154672125110859905664190161216186228319151 : Int) * 43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055) * (14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200 : Int) = (-5685471463716523473348085681339311401728403014394972560497779211969838912391522274280537261431659994253823983099742172833521442213382928454694609246241671415941 : Int) * 43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055 * 1286081523039055124366890446035541429930493377124910936239570088193481643747383065495947630029770989011065935542627824836647606955122824494482757501997757235200 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P04LogY) * q11EdgeS003G023082P04LogP6) / ((1 : Rat) - (q11EdgeS003G023082P04LogY ^ 2))))) = N3.frac (-5685471463716523473348085681339311401728403014394972560497779211969838912391522274280537261431659994253823983099742172833521442213382928454694609246241671415941) (14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G023082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (269830641811935546265331171157664408287724059073906331989961070444646798729347490700825193983602159101900583094957467521727059869887372387682158136786944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5685471463716523473348085681339311401728403014394972560497779211969838912391522274280537261431659994253823983099742172833521442213382928454694609246241671415941 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200) * (269830641811935546265331171157664408287724059073906331989961070444646798729347490700825193983602159101900583094957467521727059869887372387682158136786944000000000000000000000 : Int) = (265622934969105290440731210000301971349747262320346359346289027407033544281015844064626186226649396727117931427683687941258105825067580069609153619849095492251219862890062671 : Int) * 14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P04LogY) * q11EdgeS003G023082P04LogP6) / ((1 : Rat) - (q11EdgeS003G023082P04LogY ^ 2))))) + ((q11EdgeS003G023082P04LogK : Rat) * L2.lo)) = N3.frac (265622934969105290440731210000301971349747262320346359346289027407033544281015844064626186226649396727117931427683687941258105825067580069609153619849095492251219862890062671) (269830641811935546265331171157664408287724059073906331989961070444646798729347490700825193983602159101900583094957467521727059869887372387682158136786944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1286081523039055124366890446035541429930493377124910936239570088193481643747383065495947630029770989011065935542627824836647606955122824494482757501997757235200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17572950396714362006272839696086118492971408641204316589913829487191581501026691743579999333826269425498632118837477133074062738670707032 : Int) * 1286081523039055124366890446035541429930493377124910936239570088193481643747383065495947630029770989011065935542627824836647606955122824494482757501997757235200 + (1960715916537392474775986694042324607516129793430846224907638723165256035923217865219103571283492412062037201154672125110859905664190161216186228319151 : Int) * 43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055) * (14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200 : Int) = (-5685471420580773309525451236267604132797261649040117105019162264001787002755889483969744226611381426016990917734923747430734689774465003842511062490144648394619 : Int) * 43725963175624746553873104354102423273698600275246000879190679714745311307886185876327637393423574626738688204134020396999835084197330055 * 1286081523039055124366890446035541429930493377124910936239570088193481643747383065495947630029770989011065935542627824836647606955122824494482757501997757235200 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P04LogY) * q11EdgeS003G023082P04LogP6) / ((1 : Rat) - (q11EdgeS003G023082P04LogY ^ 2))))) = N3.frac (-5685471420580773309525451236267604132797261649040117105019162264001787002755889483969744226611381426016990917734923747430734689774465003842511062490144648394619) (14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735634318225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5685471420580773309525451236267604132797261649040117105019162264001787002755889483969744226611381426016990917734923747430734689774465003842511062490144648394619 : Int) * 735634318225 + (1 : Int) * 14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200) * (14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200 : Int) = (-5685471420561542427546529396567925547418971461633280907116502867175581694204430491735585106715931385370775141632804520758125758998799214074419318336878177351547 : Int) * 14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200 * 735634318225 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P04LogY) * q11EdgeS003G023082P04LogP6) / ((1 : Rat) - (q11EdgeS003G023082P04LogY ^ 2))))) + ((q11EdgeS003G023082P04LogUp - q11EdgeS003G023082P04LogDown) / q11EdgeS003G023082P04LogDown)) = N3.frac (-5685471420561542427546529396567925547418971461633280907116502867175581694204430491735585106715931385370775141632804520758125758998799214074419318336878177351547) (14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G023082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (269830641811935546265331171157664408287724059073906331989961070444646798729347490700825193983602159101900583094957467521727059869887372387682158136786944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5685471420561542427546529396567925547418971461633280907116502867175581694204430491735585106715931385370775141632804520758125758998799214074419318336878177351547 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200) * (269830641811935546265331171157664408287724059073906331989961070444646798729347490700825193983602159101900583094957467521727059869887372387682158136786944000000000000000000000 : Int) = (265622935792221231408860369513360539675657890497502303499879176315477095512101856418241160265310801075948339320437148135533754586750501031498068457922371939609782726526917809 : Int) * 14146896753429606368035794906390955729235427148374020298635270970128298081221213720455423930327480879121725290968906073203123676506351069439310332521975329587200 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P04LogY) * q11EdgeS003G023082P04LogP6) / ((1 : Rat) - (q11EdgeS003G023082P04LogY ^ 2))))) + ((q11EdgeS003G023082P04LogUp - q11EdgeS003G023082P04LogDown) / q11EdgeS003G023082P04LogDown)) + ((q11EdgeS003G023082P04LogK : Rat) * L2.hi)) = N3.frac (265622935792221231408860369513360539675657890497502303499879176315477095512101856418241160265310801075948339320437148135533754586750501031498068457922371939609782726526917809) (269830641811935546265331171157664408287724059073906331989961070444646798729347490700825193983602159101900583094957467521727059869887372387682158136786944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (269830641811935546265331171157664408287724059073906331989961070444646798729347490700825193983602159101900583094957467521727059869887372387682158136786944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1082365974602 : Int) * 269830641811935546265331171157664408287724059073906331989961070444646798729347490700825193983602159101900583094957467521727059869887372387682158136786944000000000000000000000 ≤ (265622934969105290440731210000301971349747262320346359346289027407033544281015844064626186226649396727117931427683687941258105825067580069609153619849095492251219862890062671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260761433339190804762600091912230968071647757380495697416018983504774290421933067320931722921754013084714511643651438767873341174673013139836616777206458167916343125864349696 rfl
  have hInt115 : (265622934969105290440731210000301971349747262320346359346289027407033544281015844064626186226649396727117931427683687941258105825067580069609153619849095492251219862890062671 : Int) * 1099511627776 < ((1082365974602 : Int)+1) * 269830641811935546265331171157664408287724059073906331989961070444646798729347490700825193983602159101900583094957467521727059869887372387682158136786944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9069208472744741502731079245433440216076301693410634573942086939872508307414423379893471061848146017186071451306028753853718695214359247845541359580485832083656874135650303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P04LogY) * q11EdgeS003G023082P04LogP6) / ((1 : Rat) - (q11EdgeS003G023082P04LogY ^ 2))))) + ((q11EdgeS003G023082P04LogK : Rat) * L2.lo))) = N3.frac (1082365974602) 1099511627776 := root129_rdn_cert (1082365974602 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (269830641811935546265331171157664408287724059073906331989961070444646798729347490700825193983602159101900583094957467521727059869887372387682158136786944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1082365977958 : Int)-1) * 269830641811935546265331171157664408287724059073906331989961070444646798729347490700825193983602159101900583094957467521727059869887372387682158136786944000000000000000000000 < (265622935792221231408860369513360539675657890497502303499879176315477095512101856418241160265310801075948339320437148135533754586750501031498068457922371939609782726526917809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4506256537050598190302846394251227320853418932807051777626246416194728649146789268987359625157330135653280925787670570014601687371065766383714057865167897298855253753462783 rfl
  have hInt119 : (265622935792221231408860369513360539675657890497502303499879176315477095512101856418241160265310801075948339320437148135533754586750501031498068457922371939609782726526917809 : Int) * 1099511627776 ≤ (1082365977958 : Int) * 269830641811935546265331171157664408287724059073906331989961070444646798729347490700825193983602159101900583094957467521727059869887372387682158136786944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265324385274884948075028324763413180966870640141099280212334824028452070080200701431837834358444828966247302169169796951712458182516306621298444078921776102701144746246537216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P04LogY) * q11EdgeS003G023082P04LogP6) / ((1 : Rat) - (q11EdgeS003G023082P04LogY ^ 2))))) + ((q11EdgeS003G023082P04LogUp - q11EdgeS003G023082P04LogDown) / q11EdgeS003G023082P04LogDown)) + ((q11EdgeS003G023082P04LogK : Rat) * L2.hi))) = N3.frac (1082365977958) 1099511627776 := root129_rup_cert (1082365977958 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G023082P04LogPositive.lo = N3.frac (541182987301) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G023082P04LogPositive.hi = N3.frac (541182988979) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1082365974602 : Int) * 549755813888 = (541182987301 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P04LogY) * q11EdgeS003G023082P04LogP6) / ((1 : Rat) - (q11EdgeS003G023082P04LogY ^ 2))))) + ((q11EdgeS003G023082P04LogK : Rat) * L2.lo))) = q11EdgeS003G023082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1082365977958 : Int) * 549755813888 = (541182988979 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G023082P04LogY * q11EdgeS003G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P04LogY) * q11EdgeS003G023082P04LogP6) / ((1 : Rat) - (q11EdgeS003G023082P04LogY ^ 2))))) + ((q11EdgeS003G023082P04LogUp - q11EdgeS003G023082P04LogDown) / q11EdgeS003G023082P04LogDown)) + ((q11EdgeS003G023082P04LogK : Rat) * L2.hi))) = q11EdgeS003G023082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G023082P04LogValue : QI := ⟨((541182987301 : Rat) / 549755813888), ((541182988979 : Rat) / 549755813888)⟩
theorem q11EdgeS003G023082P04LogValue_exact : logI q11EdgeS003G023082P04LogArgument = q11EdgeS003G023082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082P04LogArgument q11EdgeS003G023082P04LogK q11EdgeS003G023082P04LogPositive q11EdgeS003G023082P04LogValue q11EdgeS003G023082P04LogK_exact q11EdgeS003G023082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P04LogArgument = N3.frac (69819024975111642348423912695018812627503161) (26088651622897043640572477753245104025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt7 : (0 : Int) * 26088651622897043640572477753245104025000000 < (69819024975111642348423912695018812627503161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69819024975111642348423912695018812627503160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P04LogPositive.lo = N3.frac (541182987301) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G023082P04LogPositive.hi = N3.frac (541182988979) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G023082P04LogValue.lo = N3.frac (541182987301) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G023082P04LogValue.hi = N3.frac (541182988979) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541182987301 : Int) * 549755813888 = (541182987301 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G023082P04LogPositive.lo = q11EdgeS003G023082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (541182988979 : Int) * 549755813888 = (541182988979 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G023082P04LogPositive.hi = q11EdgeS003G023082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082P04AtanMagnitude : Rat := ((8185043848330335240619 : Rat) / 1680500573050000000000)
def q11EdgeS003G023082P04AtanReduced : Rat := ((1680500573050000000000 : Rat) / 8185043848330335240619)
def q11EdgeS003G023082P04AtanRatio : Rat := ((-1463041556130335240619 : Rat) / 34420675966371340962476)
def q11EdgeS003G023082P04AtanDown : Rat := ((-23367222719 : Rat) / 549755813888)
def q11EdgeS003G023082P04AtanUp : Rat := ((-46734445437 : Rat) / 1099511627776)
def q11EdgeS003G023082P04AtanIndex : Nat := 1
theorem q11EdgeS003G023082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082P04AtanArgument = q11EdgeS003G023082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082P04AtanArgument = N3.frac (8185043848330335240619) (1680500573050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (0 : Int) * 1680500573050000000000 ≤ (8185043848330335240619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8185043848330335240619 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082P04AtanMagnitude = N3.frac (8185043848330335240619) (1680500573050000000000) := rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8185043848330335240619 : Int) * 1680500573050000000000 = (8185043848330335240619 : Int) * 1680500573050000000000 := rfl
  have hBridge11 : q11EdgeS003G023082P04AtanArgument = q11EdgeS003G023082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082P04AtanMagnitude = q11EdgeS003G023082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G023082P04AtanMagnitude = N3.frac (8185043848330335240619) (1680500573050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (1 : Int) * 1680500573050000000000 < (8185043848330335240619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6504543275280335240618 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8185043848330335240619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8185043848330335240619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1680500573050000000000 * (8185043848330335240619 : Int) = (1680500573050000000000 : Int) * 1 * (8185043848330335240619 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082P04AtanMagnitude) = N3.frac (1680500573050000000000) (8185043848330335240619) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082P04AtanReduced = N3.frac (1680500573050000000000) (8185043848330335240619) := rfl
  have hInt14 : (8185043848330335240619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8185043848330335240619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1680500573050000000000 : Int) * 8185043848330335240619 = (1680500573050000000000 : Int) * 8185043848330335240619 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082P04AtanMagnitude) = q11EdgeS003G023082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082P04AtanIndex_exact : atIdx q11EdgeS003G023082P04AtanReduced = q11EdgeS003G023082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G023082P04AtanReduced = N3.frac (1680500573050000000000) (8185043848330335240619) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8185043848330335240619 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8185043848330335240618 rfl
  have hInt12 : (1 : Int) * 8185043848330335240619 ≤ (1680500573050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5258960736069664759381 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G023082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8185043848330335240619 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8185043848330335240618 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1680500573050000000000 : Int) * 8 < (3 : Int) * 8185043848330335240619 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11111126960591005721856 rfl
  have hBridge25 : q11EdgeS003G023082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G023082P04AtanIndex]
theorem q11EdgeS003G023082P04AtanRatio_exact : (q11EdgeS003G023082P04AtanReduced - (q11EdgeS003G023082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082P04AtanReduced * ((q11EdgeS003G023082P04AtanIndex : Rat) / 4)) = q11EdgeS003G023082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G023082P04AtanReduced = N3.frac (1680500573050000000000) (8185043848330335240619) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G023082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G023082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G023082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8185043848330335240619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32740175393321340962476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1680500573050000000000 : Int) * 4 - (1 : Int) * 8185043848330335240619) * (32740175393321340962476 : Int) = (-1463041556130335240619 : Int) * 8185043848330335240619 * 4 := rfl
  have hBridge16 : (q11EdgeS003G023082P04AtanReduced - ((q11EdgeS003G023082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1463041556130335240619) (32740175393321340962476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8185043848330335240619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8185043848330335240619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1680500573050000000000 : Int) * (1 : Int) * (8185043848330335240619 : Int) = (420125143262500000000 : Int) * 8185043848330335240619 * 4 := rfl
  have hBridge22 : (q11EdgeS003G023082P04AtanReduced * ((q11EdgeS003G023082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (420125143262500000000) (8185043848330335240619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8185043848330335240619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8185043848330335240619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8185043848330335240619 + (420125143262500000000 : Int) * 1) * (8185043848330335240619 : Int) = (8605168991592835240619 : Int) * 1 * 8185043848330335240619 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082P04AtanReduced * ((q11EdgeS003G023082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8605168991592835240619) (8185043848330335240619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32740175393321340962476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8185043848330335240619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34420675966371340962476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8605168991592835240619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1463041556130335240619 : Int) * 8185043848330335240619 * (34420675966371340962476 : Int) = (-1463041556130335240619 : Int) * 32740175393321340962476 * (8605168991592835240619 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082P04AtanReduced - ((q11EdgeS003G023082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P04AtanReduced * ((q11EdgeS003G023082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1463041556130335240619) (34420675966371340962476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082P04AtanRatio = N3.frac (-1463041556130335240619) (34420675966371340962476) := rfl
  have hInt35 : (34420675966371340962476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34420675966371340962476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1463041556130335240619 : Int) * 34420675966371340962476 = (-1463041556130335240619 : Int) * 34420675966371340962476 := rfl
  have hBridge38 : ((q11EdgeS003G023082P04AtanReduced - ((q11EdgeS003G023082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P04AtanReduced * ((q11EdgeS003G023082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082P04AtanDown_exact : rdn q11EdgeS003G023082P04AtanRatio = q11EdgeS003G023082P04AtanDown := by
  have hBridge1 : q11EdgeS003G023082P04AtanRatio = N3.frac (-1463041556130335240619) (34420675966371340962476) := rfl
  have hInt2 : 0 < (34420675966371340962476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-46734445438 : Int) * 34420675966371340962476 ≤ (-1463041556130335240619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4662385032155703551144 rfl
  have hInt4 : (-1463041556130335240619 : Int) * 1099511627776 < ((-46734445438 : Int)+1) * 34420675966371340962476 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29758290934215637411331 rfl
  have hBridge5 : (rdn q11EdgeS003G023082P04AtanRatio) = N3.frac (-46734445438) 1099511627776 := root129_rdn_cert (-46734445438 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46734445438 : Int) * 549755813888 = (-23367222719 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082P04AtanRatio) = q11EdgeS003G023082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082P04AtanUp_exact : rup q11EdgeS003G023082P04AtanRatio = q11EdgeS003G023082P04AtanUp := by
  have hBridge1 : q11EdgeS003G023082P04AtanRatio = N3.frac (-1463041556130335240619) (34420675966371340962476) := rfl
  have hInt2 : 0 < (34420675966371340962476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-46734445437 : Int)-1) * 34420675966371340962476 < (-1463041556130335240619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4662385032155703551143 rfl
  have hInt4 : (-1463041556130335240619 : Int) * 1099511627776 ≤ (-46734445437 : Int) * 34420675966371340962476 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29758290934215637411332 rfl
  have hBridge5 : (rup q11EdgeS003G023082P04AtanRatio) = N3.frac (-46734445437) 1099511627776 := root129_rup_cert (-46734445437 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P04AtanUp = N3.frac (-46734445437) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46734445437 : Int) * 1099511627776 = (-46734445437 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082P04AtanRatio) = q11EdgeS003G023082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082P04AtanH0 : Rat := ((8732532542510678549547258233180642274258954607297499146075966890958228461947803008685616513556779600432044379435150004037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G023082P04AtanH1 : Rat := ((9626539827182782286811072365173591897733395888832170917765789394423668281454239122037860130006843 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G023082P04AtanH2 : Rat := ((19106986785784884197244722890484021822276715796824802971830137376173531717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G023082P04AtanH3 : Rat := ((9030353118719645508781144810608316907574264461119 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G023082P04AtanH4 : Rat := ((3319631760061836082665335 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G023082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P04AtanP1 : Rat := ((546027097599349752961 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G023082P04AtanP2 : Rat := ((298145591312769820753144094808411728267521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G023082P04AtanP3 : Rat := ((162795571886553610754769483463982991354124862978450771869879681 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G023082P04AtanP4 : Rat := ((88890793619241167208645383283581779493108678316846784016002108742428211844143485441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G023082P04AtanP5 : Rat := ((48536782043217053070027660599569391233184161673290157821170970266984584589788090954875367010700850140801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G023082P04AtanP6 : Rat := ((26502398225870044355846182810107659158901465643431373758070170517746430712574814137547254482806902954221374860058761416661761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G023082P04AtanH6_exact : hsum (-q11EdgeS003G023082P04AtanDown ^ 2) 6 0 = q11EdgeS003G023082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23367222719 : Int) * (-23367222719 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04AtanDown ^ 2) = (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) := pow_two q11EdgeS003G023082P04AtanDown
  have hBridge8 : (q11EdgeS003G023082P04AtanDown ^ 2) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P04AtanDown ^ 2)) = N3.frac (-546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082P04AtanH5_exact : hsum (-q11EdgeS003G023082P04AtanDown ^ 2) 5 1 = q11EdgeS003G023082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23367222719 : Int) * (-23367222719 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04AtanDown ^ 2) = (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) := pow_two q11EdgeS003G023082P04AtanDown
  have hBridge8 : (q11EdgeS003G023082P04AtanDown ^ 2) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P04AtanDown ^ 2)) = N3.frac (-546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-546027097599349752961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH6)) = q11EdgeS003G023082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P04AtanDown ^ 2) 5 0 q11EdgeS003G023082P04AtanH6 q11EdgeS003G023082P04AtanH5 q11EdgeS003G023082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b5b20c9aaf102f33 : q11EdgeS003G023082P04AtanH4 = N3.frac (3319631760061836082665335) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanH4_exact : hsum (-q11EdgeS003G023082P04AtanDown ^ 2) 4 2 = q11EdgeS003G023082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23367222719 : Int) * (-23367222719 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04AtanDown ^ 2) = (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) := pow_two q11EdgeS003G023082P04AtanDown
  have hBridge8 : (q11EdgeS003G023082P04AtanDown ^ 2) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P04AtanDown ^ 2)) = N3.frac (-546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P04AtanH4 = N3.frac (3319631760061836082665335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b5b20c9aaf102f33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-546027097599349752961 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-546027097599349752961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH5) = N3.frac (-546027097599349752961) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-546027097599349752961 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319631760061836082665335 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH5)) = N3.frac (3319631760061836082665335) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319631760061836082665335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319631760061836082665335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH5)) = q11EdgeS003G023082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P04AtanDown ^ 2) 4 1 q11EdgeS003G023082P04AtanH5 q11EdgeS003G023082P04AtanH4 q11EdgeS003G023082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7924acfc9cc25abe : q11EdgeS003G023082P04AtanH3 = N3.frac (9030353118719645508781144810608316907574264461119) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanH3_exact : hsum (-q11EdgeS003G023082P04AtanDown ^ 2) 3 3 = q11EdgeS003G023082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23367222719 : Int) * (-23367222719 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04AtanDown ^ 2) = (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) := pow_two q11EdgeS003G023082P04AtanDown
  have hBridge8 : (q11EdgeS003G023082P04AtanDown ^ 2) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P04AtanDown ^ 2)) = N3.frac (-546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P04AtanH3 = N3.frac (9030353118719645508781144810608316907574264461119) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7924acfc9cc25abe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P04AtanH4 = N3.frac (3319631760061836082665335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b5b20c9aaf102f33
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-546027097599349752961 : Int) * (3319631760061836082665335 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1812608895045185372022155974812039506688306935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH4) = N3.frac (-1812608895045185372022155974812039506688306935) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1812608895045185372022155974812039506688306935 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9030353118719645508781144810608316907574264461119 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH4)) = N3.frac (9030353118719645508781144810608316907574264461119) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9030353118719645508781144810608316907574264461119 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9030353118719645508781144810608316907574264461119 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH4)) = q11EdgeS003G023082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P04AtanDown ^ 2) 3 2 q11EdgeS003G023082P04AtanH4 q11EdgeS003G023082P04AtanH3 q11EdgeS003G023082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e56f0fffaa9a6855 : q11EdgeS003G023082P04AtanH2 = N3.frac (19106986785784884197244722890484021822276715796824802971830137376173531717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanH2_exact : hsum (-q11EdgeS003G023082P04AtanDown ^ 2) 2 4 = q11EdgeS003G023082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23367222719 : Int) * (-23367222719 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04AtanDown ^ 2) = (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) := pow_two q11EdgeS003G023082P04AtanDown
  have hBridge8 : (q11EdgeS003G023082P04AtanDown ^ 2) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P04AtanDown ^ 2)) = N3.frac (-546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P04AtanH2 = N3.frac (19106986785784884197244722890484021822276715796824802971830137376173531717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e56f0fffaa9a6855
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P04AtanH3 = N3.frac (9030353118719645508781144810608316907574264461119) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7924acfc9cc25abe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-546027097599349752961 : Int) * (9030353118719645508781144810608316907574264461119 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4930817503711724304884071949578546383551654806301711816075954439623359 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH3) = N3.frac (-4930817503711724304884071949578546383551654806301711816075954439623359) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4930817503711724304884071949578546383551654806301711816075954439623359 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19106986785784884197244722890484021822276715796824802971830137376173531717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH3)) = N3.frac (19106986785784884197244722890484021822276715796824802971830137376173531717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19106986785784884197244722890484021822276715796824802971830137376173531717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19106986785784884197244722890484021822276715796824802971830137376173531717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH3)) = q11EdgeS003G023082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P04AtanDown ^ 2) 2 3 q11EdgeS003G023082P04AtanH3 q11EdgeS003G023082P04AtanH2 q11EdgeS003G023082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c790c38bb51a442f : q11EdgeS003G023082P04AtanH1 = N3.frac (9626539827182782286811072365173591897733395888832170917765789394423668281454239122037860130006843) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanH1_exact : hsum (-q11EdgeS003G023082P04AtanDown ^ 2) 1 5 = q11EdgeS003G023082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23367222719 : Int) * (-23367222719 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04AtanDown ^ 2) = (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) := pow_two q11EdgeS003G023082P04AtanDown
  have hBridge8 : (q11EdgeS003G023082P04AtanDown ^ 2) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P04AtanDown ^ 2)) = N3.frac (-546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P04AtanH1 = N3.frac (9626539827182782286811072365173591897733395888832170917765789394423668281454239122037860130006843) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c790c38bb51a442f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P04AtanH2 = N3.frac (19106986785784884197244722890484021822276715796824802971830137376173531717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e56f0fffaa9a6855
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-546027097599349752961 : Int) * (19106986785784884197244722890484021822276715796824802971830137376173531717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-10432932538511248994591973208567056821774905394133571643714734617987121970135234511050848164037 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH2) = N3.frac (-10432932538511248994591973208567056821774905394133571643714734617987121970135234511050848164037) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-10432932538511248994591973208567056821774905394133571643714734617987121970135234511050848164037 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9626539827182782286811072365173591897733395888832170917765789394423668281454239122037860130006843 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH2)) = N3.frac (9626539827182782286811072365173591897733395888832170917765789394423668281454239122037860130006843) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9626539827182782286811072365173591897733395888832170917765789394423668281454239122037860130006843 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9626539827182782286811072365173591897733395888832170917765789394423668281454239122037860130006843 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH2)) = q11EdgeS003G023082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P04AtanDown ^ 2) 1 4 q11EdgeS003G023082P04AtanH2 q11EdgeS003G023082P04AtanH1 q11EdgeS003G023082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c64a8b2bfc04d1c3 : q11EdgeS003G023082P04AtanH0 = N3.frac (8732532542510678549547258233180642274258954607297499146075966890958228461947803008685616513556779600432044379435150004037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanH0_exact : hsum (-q11EdgeS003G023082P04AtanDown ^ 2) 0 6 = q11EdgeS003G023082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23367222719 : Int) * (-23367222719 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P04AtanDown ^ 2) = (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) := pow_two q11EdgeS003G023082P04AtanDown
  have hBridge8 : (q11EdgeS003G023082P04AtanDown ^ 2) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P04AtanDown ^ 2)) = N3.frac (-546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P04AtanH0 = N3.frac (8732532542510678549547258233180642274258954607297499146075966890958228461947803008685616513556779600432044379435150004037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c64a8b2bfc04d1c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P04AtanH1 = N3.frac (9626539827182782286811072365173591897733395888832170917765789394423668281454239122037860130006843) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c790c38bb51a442f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-546027097599349752961 : Int) * (9626539827182782286811072365173591897733395888832170917765789394423668281454239122037860130006843 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-5256351601761160567741699427205523155528373320918307008246654367302798099418416501611171126499292073233443695289512123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH1) = N3.frac (-5256351601761160567741699427205523155528373320918307008246654367302798099418416501611171126499292073233443695289512123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-5256351601761160567741699427205523155528373320918307008246654367302798099418416501611171126499292073233443695289512123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732532542510678549547258233180642274258954607297499146075966890958228461947803008685616513556779600432044379435150004037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH1)) = N3.frac (8732532542510678549547258233180642274258954607297499146075966890958228461947803008685616513556779600432044379435150004037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732532542510678549547258233180642274258954607297499146075966890958228461947803008685616513556779600432044379435150004037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732532542510678549547258233180642274258954607297499146075966890958228461947803008685616513556779600432044379435150004037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P04AtanDown ^ 2)) * q11EdgeS003G023082P04AtanH1)) = q11EdgeS003G023082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P04AtanDown ^ 2) 0 5 q11EdgeS003G023082P04AtanH1 q11EdgeS003G023082P04AtanH0 q11EdgeS003G023082P04AtanH1_exact hBridge33
theorem q11EdgeS003G023082P04AtanP0_exact : (q11EdgeS003G023082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G023082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9063930150a75ac1 : q11EdgeS003G023082P04AtanP1 = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanP1_exact : (q11EdgeS003G023082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G023082P04AtanP1 = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9063930150a75ac1
  have hBridge2 : q11EdgeS003G023082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23367222719 : Int) * (-23367222719 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P04AtanDown ^ 2) = (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) := pow_two q11EdgeS003G023082P04AtanDown
  have hBridge10 : (q11EdgeS003G023082P04AtanDown ^ 2) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (546027097599349752961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P04AtanP0 * (q11EdgeS003G023082P04AtanDown ^ 2)) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (546027097599349752961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (546027097599349752961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P04AtanP0 * (q11EdgeS003G023082P04AtanDown ^ 2)) = q11EdgeS003G023082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P04AtanDown ^ 2) 0 q11EdgeS003G023082P04AtanP0 q11EdgeS003G023082P04AtanP1 q11EdgeS003G023082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_92b703072c1932c0 : q11EdgeS003G023082P04AtanP2 = N3.frac (298145591312769820753144094808411728267521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanP2_exact : (q11EdgeS003G023082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G023082P04AtanP2 = N3.frac (298145591312769820753144094808411728267521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_92b703072c1932c0
  have hBridge2 : q11EdgeS003G023082P04AtanP1 = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9063930150a75ac1
  have hBridge3 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23367222719 : Int) * (-23367222719 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P04AtanDown ^ 2) = (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) := pow_two q11EdgeS003G023082P04AtanDown
  have hBridge10 : (q11EdgeS003G023082P04AtanDown ^ 2) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (546027097599349752961 : Int) * (546027097599349752961 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (298145591312769820753144094808411728267521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P04AtanP1 * (q11EdgeS003G023082P04AtanDown ^ 2)) = N3.frac (298145591312769820753144094808411728267521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298145591312769820753144094808411728267521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (298145591312769820753144094808411728267521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P04AtanP1 * (q11EdgeS003G023082P04AtanDown ^ 2)) = q11EdgeS003G023082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P04AtanDown ^ 2) 1 q11EdgeS003G023082P04AtanP1 q11EdgeS003G023082P04AtanP2 q11EdgeS003G023082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9edf965327c875eb : q11EdgeS003G023082P04AtanP3 = N3.frac (162795571886553610754769483463982991354124862978450771869879681) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanP3_exact : (q11EdgeS003G023082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G023082P04AtanP3 = N3.frac (162795571886553610754769483463982991354124862978450771869879681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9edf965327c875eb
  have hBridge2 : q11EdgeS003G023082P04AtanP2 = N3.frac (298145591312769820753144094808411728267521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_92b703072c1932c0
  have hBridge3 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23367222719 : Int) * (-23367222719 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P04AtanDown ^ 2) = (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) := pow_two q11EdgeS003G023082P04AtanDown
  have hBridge10 : (q11EdgeS003G023082P04AtanDown ^ 2) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298145591312769820753144094808411728267521 : Int) * (546027097599349752961 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (162795571886553610754769483463982991354124862978450771869879681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P04AtanP2 * (q11EdgeS003G023082P04AtanDown ^ 2)) = N3.frac (162795571886553610754769483463982991354124862978450771869879681) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162795571886553610754769483463982991354124862978450771869879681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (162795571886553610754769483463982991354124862978450771869879681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P04AtanP2 * (q11EdgeS003G023082P04AtanDown ^ 2)) = q11EdgeS003G023082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P04AtanDown ^ 2) 2 q11EdgeS003G023082P04AtanP2 q11EdgeS003G023082P04AtanP3 q11EdgeS003G023082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4ca950a0ff7f2994 : q11EdgeS003G023082P04AtanP4 = N3.frac (88890793619241167208645383283581779493108678316846784016002108742428211844143485441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanP4_exact : (q11EdgeS003G023082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G023082P04AtanP4 = N3.frac (88890793619241167208645383283581779493108678316846784016002108742428211844143485441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4ca950a0ff7f2994
  have hBridge2 : q11EdgeS003G023082P04AtanP3 = N3.frac (162795571886553610754769483463982991354124862978450771869879681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9edf965327c875eb
  have hBridge3 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23367222719 : Int) * (-23367222719 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P04AtanDown ^ 2) = (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) := pow_two q11EdgeS003G023082P04AtanDown
  have hBridge10 : (q11EdgeS003G023082P04AtanDown ^ 2) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162795571886553610754769483463982991354124862978450771869879681 : Int) * (546027097599349752961 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (88890793619241167208645383283581779493108678316846784016002108742428211844143485441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P04AtanP3 * (q11EdgeS003G023082P04AtanDown ^ 2)) = N3.frac (88890793619241167208645383283581779493108678316846784016002108742428211844143485441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88890793619241167208645383283581779493108678316846784016002108742428211844143485441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (88890793619241167208645383283581779493108678316846784016002108742428211844143485441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P04AtanP3 * (q11EdgeS003G023082P04AtanDown ^ 2)) = q11EdgeS003G023082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P04AtanDown ^ 2) 3 q11EdgeS003G023082P04AtanP3 q11EdgeS003G023082P04AtanP4 q11EdgeS003G023082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_00935316c19fa9e9 : q11EdgeS003G023082P04AtanP5 = N3.frac (48536782043217053070027660599569391233184161673290157821170970266984584589788090954875367010700850140801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanP5_exact : (q11EdgeS003G023082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G023082P04AtanP5 = N3.frac (48536782043217053070027660599569391233184161673290157821170970266984584589788090954875367010700850140801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_00935316c19fa9e9
  have hBridge2 : q11EdgeS003G023082P04AtanP4 = N3.frac (88890793619241167208645383283581779493108678316846784016002108742428211844143485441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4ca950a0ff7f2994
  have hBridge3 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23367222719 : Int) * (-23367222719 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P04AtanDown ^ 2) = (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) := pow_two q11EdgeS003G023082P04AtanDown
  have hBridge10 : (q11EdgeS003G023082P04AtanDown ^ 2) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88890793619241167208645383283581779493108678316846784016002108742428211844143485441 : Int) * (546027097599349752961 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (48536782043217053070027660599569391233184161673290157821170970266984584589788090954875367010700850140801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P04AtanP4 * (q11EdgeS003G023082P04AtanDown ^ 2)) = N3.frac (48536782043217053070027660599569391233184161673290157821170970266984584589788090954875367010700850140801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48536782043217053070027660599569391233184161673290157821170970266984584589788090954875367010700850140801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (48536782043217053070027660599569391233184161673290157821170970266984584589788090954875367010700850140801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P04AtanP4 * (q11EdgeS003G023082P04AtanDown ^ 2)) = q11EdgeS003G023082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P04AtanDown ^ 2) 4 q11EdgeS003G023082P04AtanP4 q11EdgeS003G023082P04AtanP5 q11EdgeS003G023082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_de716d199c589f5f : q11EdgeS003G023082P04AtanP6 = N3.frac (26502398225870044355846182810107659158901465643431373758070170517746430712574814137547254482806902954221374860058761416661761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanP6_exact : (q11EdgeS003G023082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G023082P04AtanP6 = N3.frac (26502398225870044355846182810107659158901465643431373758070170517746430712574814137547254482806902954221374860058761416661761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_de716d199c589f5f
  have hBridge2 : q11EdgeS003G023082P04AtanP5 = N3.frac (48536782043217053070027660599569391233184161673290157821170970266984584589788090954875367010700850140801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_00935316c19fa9e9
  have hBridge3 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23367222719 : Int) * (-23367222719 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (546027097599349752961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P04AtanDown ^ 2) = (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanDown) := pow_two q11EdgeS003G023082P04AtanDown
  have hBridge10 : (q11EdgeS003G023082P04AtanDown ^ 2) = N3.frac (546027097599349752961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48536782043217053070027660599569391233184161673290157821170970266984584589788090954875367010700850140801 : Int) * (546027097599349752961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (26502398225870044355846182810107659158901465643431373758070170517746430712574814137547254482806902954221374860058761416661761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P04AtanP5 * (q11EdgeS003G023082P04AtanDown ^ 2)) = N3.frac (26502398225870044355846182810107659158901465643431373758070170517746430712574814137547254482806902954221374860058761416661761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26502398225870044355846182810107659158901465643431373758070170517746430712574814137547254482806902954221374860058761416661761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (26502398225870044355846182810107659158901465643431373758070170517746430712574814137547254482806902954221374860058761416661761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P04AtanP5 * (q11EdgeS003G023082P04AtanDown ^ 2)) = q11EdgeS003G023082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P04AtanDown ^ 2) 5 q11EdgeS003G023082P04AtanP5 q11EdgeS003G023082P04AtanP6 q11EdgeS003G023082P04AtanP5_exact hBridge19
def q11EdgeS003G023082P04AtanSeries : QI := ⟨((-801734042851752141618694765167994743331432336500169607832807004519489719178458479738190537235409475141363263349849709330158163347265630533043870889872151351 : Rat) / (45045 * 2 ^ 507)), ((-801734042834586712101326753756452661616932572697546252648118535223965711902871115422679244887322202435574210807895529959424835721554416582283256045221227721 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G023082P04AtanShifted : QI := ⟨((364483975272774489079360359402365260409505458684127074987359116571430661344922839693061363630083274065047506191841210216593553262550080043885809168751180679447573396658297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((364483975274411512009039770401120581875130674315171915929785580784068613172621521371121820968798227051661407261197383701109880208948038366487587563722544887449885006161799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G023082P04AtanPositive : QI := ⟨((2462832062135317117138051126555104815699262979729252712718625347764834848031565692082077147256285678159114572474868667862638803318851289686137384601635724661315363984578681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2462832062136954140076730164014595104848893574382123676940568330590998791890653220175902396273409357056660901602624521080972372128440528733751992056733395481261473416669063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G023082P04AtanValue : QI := ⟨((376114567281 : Rat) / 274877906944), ((752229134563 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4d16f05d823c0b87 : q11EdgeS003G023082P04AtanSeries.lo = N3.frac (-801734042851752141618694765167994743331432336500169607832807004519489719178458479738190537235409475141363263349849709330158163347265630533043870889872151351) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2950dc986f6de91 : q11EdgeS003G023082P04AtanSeries.hi = N3.frac (-801734042834586712101326753756452661616932572697546252648118535223965711902871115422679244887322202435574210807895529959424835721554416582283256045221227721) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanSeries_exact : atser q11EdgeS003G023082P04AtanRatio = q11EdgeS003G023082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082P04AtanRatio q11EdgeS003G023082P04AtanDown q11EdgeS003G023082P04AtanUp q11EdgeS003G023082P04AtanH0 q11EdgeS003G023082P04AtanP6 q11EdgeS003G023082P04AtanSeries
    q11EdgeS003G023082P04AtanDown_exact q11EdgeS003G023082P04AtanUp_exact q11EdgeS003G023082P04AtanH0_exact q11EdgeS003G023082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P04AtanDown = N3.frac (-23367222719) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G023082P04AtanUp = N3.frac (-46734445437) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082P04AtanH0 = N3.frac (8732532542510678549547258233180642274258954607297499146075966890958228461947803008685616513556779600432044379435150004037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c64a8b2bfc04d1c3
  have hBridge7 : q11EdgeS003G023082P04AtanP6 = N3.frac (26502398225870044355846182810107659158901465643431373758070170517746430712574814137547254482806902954221374860058761416661761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_de716d199c589f5f
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-23367222719 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23367222718 rfl
  have hBridge11 : q11EdgeS003G023082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-23367222719 : Int) * (8732532542510678549547258233180642274258954607297499146075966890958228461947803008685616513556779600432044379435150004037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-204055032821762361103086659750538503782075672988831845238069433234290911796019129456695092524105551775691409638753293561506328116603 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanH0) = N3.frac (-204055032821762361103086659750538503782075672988831845238069433234290911796019129456695092524105551775691409638753293561506328116603) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G023082P04AtanDown) = N3.frac (23367222719) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-23367222719) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (23367222719 : Int) * (26502398225870044355846182810107659158901465643431373758070170517746430712574814137547254482806902954221374860058761416661761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (619287441931535794013466643429774955933790759065587549996957698118488388428037555902096595886720057601909927585380535450419326777748159 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G023082P04AtanDown) * q11EdgeS003G023082P04AtanP6) = N3.frac (619287441931535794013466643429774955933790759065587549996957698118488388428037555902096595886720057601909927585380535450419326777748159) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (619287441931535794013466643429774955933790759065587549996957698118488388428037555902096595886720057601909927585380535450419326777748159 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (619287441931535794013466643429774955933790759065587549996957698118488388428037555902096595886720057601909927585380535450419326777748159 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G023082P04AtanDown) * q11EdgeS003G023082P04AtanP6) / (13 : Rat)) = N3.frac (619287441931535794013466643429774955933790759065587549996957698118488388428037555902096595886720057601909927585380535450419326777748159) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-204055032821762361103086659750538503782075672988831845238069433234290911796019129456695092524105551775691409638753293561506328116603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (619287441931535794013466643429774955933790759065587549996957698118488388428037555902096595886720057601909927585380535450419326777748159 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-801734042851752141618694765167994743331432336500169607832807004519489719178458479738190537235409475141363263349849709330158163347265630533043870889872151351 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanH0) - (((-q11EdgeS003G023082P04AtanDown) * q11EdgeS003G023082P04AtanP6) / (13 : Rat))) = N3.frac (-801734042851752141618694765167994743331432336500169607832807004519489719178458479738190537235409475141363263349849709330158163347265630533043870889872151351) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-204055032821762361103086659750538503782075672988831845238069433234290911796019129456695092524105551775691409638753293561506328116603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (619287441931535794013466643429774955933790759065587549996957698118488388428037555902096595886720057601909927585380535450419326777748159 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-801734042851752137327032792582451690818108497531829163211637044194967997699541631777066005429109212739833853854879710148922365180578519861637936320077409481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanH0) + (((-q11EdgeS003G023082P04AtanDown) * q11EdgeS003G023082P04AtanP6) / (13 : Rat))) = N3.frac (-801734042851752137327032792582451690818108497531829163211637044194967997699541631777066005429109212739833853854879710148922365180578519861637936320077409481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-46734445437 : Int) * 549755813888 - (-23367222719 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G023082P04AtanUp - q11EdgeS003G023082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-801734042851752137327032792582451690818108497531829163211637044194967997699541631777066005429109212739833853854879710148922365180578519861637936320077409481 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-801734042834586712101326753756452661616932572697546252648118535223965711902871115422679244887322202435574210807895529959424835721554416582283256045221227721 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanH0) + (((-q11EdgeS003G023082P04AtanDown) * q11EdgeS003G023082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P04AtanUp - q11EdgeS003G023082P04AtanDown)) = N3.frac (-801734042834586712101326753756452661616932572697546252648118535223965711902871115422679244887322202435574210807895529959424835721554416582283256045221227721) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G023082P04AtanSeries.lo = N3.frac (-801734042851752141618694765167994743331432336500169607832807004519489719178458479738190537235409475141363263349849709330158163347265630533043870889872151351) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d16f05d823c0b87
  have hBridge53 : q11EdgeS003G023082P04AtanSeries.hi = N3.frac (-801734042834586712101326753756452661616932572697546252648118535223965711902871115422679244887322202435574210807895529959424835721554416582283256045221227721) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2950dc986f6de91
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-801734042851752141618694765167994743331432336500169607832807004519489719178458479738190537235409475141363263349849709330158163347265630533043870889872151351 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-801734042851752141618694765167994743331432336500169607832807004519489719178458479738190537235409475141363263349849709330158163347265630533043870889872151351 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanH0) - (((-q11EdgeS003G023082P04AtanDown) * q11EdgeS003G023082P04AtanP6) / (13 : Rat))) = q11EdgeS003G023082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-801734042834586712101326753756452661616932572697546252648118535223965711902871115422679244887322202435574210807895529959424835721554416582283256045221227721 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-801734042834586712101326753756452661616932572697546252648118535223965711902871115422679244887322202435574210807895529959424835721554416582283256045221227721 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G023082P04AtanDown * q11EdgeS003G023082P04AtanH0) + (((-q11EdgeS003G023082P04AtanDown) * q11EdgeS003G023082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P04AtanUp - q11EdgeS003G023082P04AtanDown)) = q11EdgeS003G023082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e44341dffc3b89b8 : q11EdgeS003G023082P04AtanShifted.lo = N3.frac (364483975272774489079360359402365260409505458684127074987359116571430661344922839693061363630083274065047506191841210216593553262550080043885809168751180679447573396658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_880c1339ea4bd402 : q11EdgeS003G023082P04AtanShifted.hi = N3.frac (364483975274411512009039770401120581875130674315171915929785580784068613172621521371121820968798227051661407261197383701109880208948038366487587563722544887449885006161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanShifted_exact : atanS q11EdgeS003G023082P04AtanReduced = q11EdgeS003G023082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082P04AtanReduced q11EdgeS003G023082P04AtanRatio q11EdgeS003G023082P04AtanIndex q11EdgeS003G023082P04AtanSeries q11EdgeS003G023082P04AtanShifted
    q11EdgeS003G023082P04AtanIndex_exact q11EdgeS003G023082P04AtanRatio_exact q11EdgeS003G023082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G023082P04AtanSeries.lo = N3.frac (-801734042851752141618694765167994743331432336500169607832807004519489719178458479738190537235409475141363263349849709330158163347265630533043870889872151351) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d16f05d823c0b87
  have hBridge9 : q11EdgeS003G023082P04AtanSeries.hi = N3.frac (-801734042834586712101326753756452661616932572697546252648118535223965711902871115422679244887322202435574210807895529959424835721554416582283256045221227721) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2950dc986f6de91
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-801734042851752141618694765167994743331432336500169607832807004519489719178458479738190537235409475141363263349849709330158163347265630533043870889872151351 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (364483975272774489079360359402365260409505458684127074987359116571430661344922839693061363630083274065047506191841210216593553262550080043885809168751180679447573396658297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G023082P04AtanSeries.lo) = N3.frac (364483975272774489079360359402365260409505458684127074987359116571430661344922839693061363630083274065047506191841210216593553262550080043885809168751180679447573396658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-801734042834586712101326753756452661616932572697546252648118535223965711902871115422679244887322202435574210807895529959424835721554416582283256045221227721 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (364483975274411512009039770401120581875130674315171915929785580784068613172621521371121820968798227051661407261197383701109880208948038366487587563722544887449885006161799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G023082P04AtanSeries.hi) = N3.frac (364483975274411512009039770401120581875130674315171915929785580784068613172621521371121820968798227051661407261197383701109880208948038366487587563722544887449885006161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G023082P04AtanShifted.lo = N3.frac (364483975272774489079360359402365260409505458684127074987359116571430661344922839693061363630083274065047506191841210216593553262550080043885809168751180679447573396658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e44341dffc3b89b8
  have hBridge21 : q11EdgeS003G023082P04AtanShifted.hi = N3.frac (364483975274411512009039770401120581875130674315171915929785580784068613172621521371121820968798227051661407261197383701109880208948038366487587563722544887449885006161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_880c1339ea4bd402
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (364483975272774489079360359402365260409505458684127074987359116571430661344922839693061363630083274065047506191841210216593553262550080043885809168751180679447573396658297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (364483975272774489079360359402365260409505458684127074987359116571430661344922839693061363630083274065047506191841210216593553262550080043885809168751180679447573396658297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G023082P04AtanSeries.lo) = q11EdgeS003G023082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (364483975274411512009039770401120581875130674315171915929785580784068613172621521371121820968798227051661407261197383701109880208948038366487587563722544887449885006161799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (364483975274411512009039770401120581875130674315171915929785580784068613172621521371121820968798227051661407261197383701109880208948038366487587563722544887449885006161799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G023082P04AtanSeries.hi) = q11EdgeS003G023082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G023082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_352841b5487ce5b8 : q11EdgeS003G023082P04AtanPositive.lo = N3.frac (2462832062135317117138051126555104815699262979729252712718625347764834848031565692082077147256285678159114572474868667862638803318851289686137384601635724661315363984578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7572ae119ef5acab : q11EdgeS003G023082P04AtanPositive.hi = N3.frac (2462832062136954140076730164014595104848893574382123676940568330590998791890653220175902396273409357056660901602624521080972372128440528733751992056733395481261473416669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P04AtanPositive_exact : atanP q11EdgeS003G023082P04AtanMagnitude = q11EdgeS003G023082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082P04AtanMagnitude q11EdgeS003G023082P04AtanReduced q11EdgeS003G023082P04AtanShifted q11EdgeS003G023082P04AtanPositive
    q11EdgeS003G023082P04AtanReduced_exact q11EdgeS003G023082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P04AtanMagnitude = N3.frac (8185043848330335240619) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (1 : Int) * 1680500573050000000000 < (8185043848330335240619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6504543275280335240618 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082P04AtanShifted.lo = N3.frac (364483975272774489079360359402365260409505458684127074987359116571430661344922839693061363630083274065047506191841210216593553262550080043885809168751180679447573396658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e44341dffc3b89b8
  have hBridge24 : q11EdgeS003G023082P04AtanShifted.hi = N3.frac (364483975274411512009039770401120581875130674315171915929785580784068613172621521371121820968798227051661407261197383701109880208948038366487587563722544887449885006161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_880c1339ea4bd402
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (364483975274411512009039770401120581875130674315171915929785580784068613172621521371121820968798227051661407261197383701109880208948038366487587563722544887449885006161799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2462832062135317117138051126555104815699262979729252712718625347764834848031565692082077147256285678159114572474868667862638803318851289686137384601635724661315363984578681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P04AtanShifted.hi) = N3.frac (2462832062135317117138051126555104815699262979729252712718625347764834848031565692082077147256285678159114572474868667862638803318851289686137384601635724661315363984578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (364483975272774489079360359402365260409505458684127074987359116571430661344922839693061363630083274065047506191841210216593553262550080043885809168751180679447573396658297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2462832062136954140076730164014595104848893574382123676940568330590998791890653220175902396273409357056660901602624521080972372128440528733751992056733395481261473416669063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P04AtanShifted.lo) = N3.frac (2462832062136954140076730164014595104848893574382123676940568330590998791890653220175902396273409357056660901602624521080972372128440528733751992056733395481261473416669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082P04AtanPositive.lo = N3.frac (2462832062135317117138051126555104815699262979729252712718625347764834848031565692082077147256285678159114572474868667862638803318851289686137384601635724661315363984578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_352841b5487ce5b8
  have hBridge46 : q11EdgeS003G023082P04AtanPositive.hi = N3.frac (2462832062136954140076730164014595104848893574382123676940568330590998791890653220175902396273409357056660901602624521080972372128440528733751992056733395481261473416669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7572ae119ef5acab
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2462832062135317117138051126555104815699262979729252712718625347764834848031565692082077147256285678159114572474868667862638803318851289686137384601635724661315363984578681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2462832062135317117138051126555104815699262979729252712718625347764834848031565692082077147256285678159114572474868667862638803318851289686137384601635724661315363984578681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P04AtanShifted.hi) = q11EdgeS003G023082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2462832062136954140076730164014595104848893574382123676940568330590998791890653220175902396273409357056660901602624521080972372128440528733751992056733395481261473416669063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2462832062136954140076730164014595104848893574382123676940568330590998791890653220175902396273409357056660901602624521080972372128440528733751992056733395481261473416669063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P04AtanShifted.lo) = q11EdgeS003G023082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082P04AtanValue_exact : atanI q11EdgeS003G023082P04AtanArgument = q11EdgeS003G023082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082P04AtanArgument q11EdgeS003G023082P04AtanMagnitude q11EdgeS003G023082P04AtanPositive q11EdgeS003G023082P04AtanValue
    q11EdgeS003G023082P04AtanMagnitude_exact q11EdgeS003G023082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P04AtanArgument = N3.frac (8185043848330335240619) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (0 : Int) * 1680500573050000000000 ≤ (8185043848330335240619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8185043848330335240619 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P04AtanPositive.lo = N3.frac (2462832062135317117138051126555104815699262979729252712718625347764834848031565692082077147256285678159114572474868667862638803318851289686137384601635724661315363984578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_352841b5487ce5b8
  have hBridge10 : q11EdgeS003G023082P04AtanPositive.hi = N3.frac (2462832062136954140076730164014595104848893574382123676940568330590998791890653220175902396273409357056660901602624521080972372128440528733751992056733395481261473416669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7572ae119ef5acab
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1504458269124 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2462832062135317117138051126555104815699262979729252712718625347764834848031565692082077147256285678159114572474868667862638803318851289686137384601635724661315363984578681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1349371686252760130491945914100311151278288699663343101893695971150258215134457642442285893478366143839772557153765313428698624505272418100349552257578151962030907857043456 rfl
  have hInt13 : (2462832062135317117138051126555104815699262979729252712718625347764834848031565692082077147256285678159114572474868667862638803318851289686137384601635724661315363984578681 : Int) * 1099511627776 < ((1504458269124 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 450553605894233406309129890264913504625015023041855304384073312002700120547287539744199718201569802923675815484490831573867187519988904288410012259797848037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G023082P04AtanPositive.lo) = N3.frac (1504458269124) 1099511627776 := root129_rdn_cert (1504458269124 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1504458269126 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2462832062136954140076730164014595104848893574382123676940568330590998791890653220175902396273409357056660901602624521080972372128440528733751992056733395481261473416669063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1349372150119406101983917591910332451243980520313331080272257442342507063954642461562000563953135668708604618517179736400899635655928108581294860045365542237953751030693887 rfl
  have hInt17 : (2462832062136954140076730164014595104848893574382123676940568330590998791890653220175902396273409357056660901602624521080972372128440528733751992056733395481261473416669063 : Int) * 1099511627776 ≤ (1504458269126 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 450553142027587434817158212454892204659323202391867326005511840810451271727102720624485047726800278054843754121076408601666176369333213807464704472010457762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G023082P04AtanPositive.hi) = N3.frac (1504458269126) 1099511627776 := root129_rup_cert (1504458269126 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082P04AtanValue.lo = N3.frac (376114567281) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G023082P04AtanValue.hi = N3.frac (752229134563) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1504458269124 : Int) * 274877906944 = (376114567281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082P04AtanPositive.lo) = q11EdgeS003G023082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1504458269126 : Int) * 549755813888 = (752229134563 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082P04AtanPositive.hi) = q11EdgeS003G023082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082P04 : EV := ⟨⟨((-199864848453 : Rat) / 549755813888), ((-399729694215 : Rat) / 1099511627776)⟩, ⟨((541182987301 : Rat) / 1099511627776), ((541182988979 : Rat) / 1099511627776)⟩, ⟨((376114567281 : Rat) / 274877906944), ((752229134563 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G023082P04AtU_exact : edge q11EdgeS003G023082P04U q11EdgeS003G023082Y = q11EdgeS003G023082P04 := by
  refine q11Edge082_exact q11EdgeS003G023082P04U q11EdgeS003G023082Y q11EdgeS003G023082P04LogArgument q11EdgeS003G023082P04AtanArgument q11EdgeS003G023082P04LogValue q11EdgeS003G023082P04AtanValue q11EdgeS003G023082P04
    q11EdgeS003G023082P04LogArgument_exact q11EdgeS003G023082P04AtanArgument_exact q11EdgeS003G023082P04LogValue_exact q11EdgeS003G023082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P04U = N3.frac (8185043848330335240619) (5107705122938974405000) := rfl
  have hBridge5 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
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
  have hInt17 : 0 < (5107705122938974405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5107705122938974404999 rfl
  have hInt18 : (0 : Int) * 5107705122938974405000 ≤ (8185043848330335240619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8185043848330335240619 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082P04LogValue.lo = N3.frac (541182987301) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G023082P04LogValue.hi = N3.frac (541182988979) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (541182987301 : Int) * (1099511627776 : Int) = (541182987301 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.lo) = N3.frac (541182987301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (541182988979 : Int) * (1099511627776 : Int) = (541182988979 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.hi) = N3.frac (541182988979) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082P04AtanValue.lo = N3.frac (376114567281) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G023082P04AtanValue.hi = N3.frac (752229134563) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((541182987301 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-558328640475 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.lo) - (1 : Rat)) = N3.frac (-558328640475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (224639246956897837806142042931200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8185043848330335240619 : Int) * (-558328640475 : Int) * (224639246956897837806142042931200 : Int) = (-182797776162661526943831530698161 : Int) * 5107705122938974405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.lo) - (1 : Rat))) = N3.frac (-182797776162661526943831530698161) (224639246956897837806142042931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2193742646063455447325605888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (376114567281 : Int) * (2193742646063455447325605888 : Int) = (987594915387770750589140625 : Int) * 1021541024587794881 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082P04AtanValue.lo) = N3.frac (987594915387770750589140625) (2193742646063455447325605888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (224639246956897837806142042931200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2193742646063455447325605888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (224639246956897837806142042931200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-182797776162661526943831530698161 : Int) * 2193742646063455447325605888 + (987594915387770750589140625 : Int) * 224639246956897837806142042931200) * (224639246956897837806142042931200 : Int) = (-81668056826953802083503530698161 : Int) * 224639246956897837806142042931200 * 2193742646063455447325605888 := rfl
  have hBridge57 : ((q11EdgeS003G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P04AtanValue.lo)) = N3.frac (-81668056826953802083503530698161) (224639246956897837806142042931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((541182988979 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-558328638797 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.hi) - (1 : Rat)) = N3.frac (-558328638797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8185043848330335240619 : Int) * (-558328638797 : Int) * (5615981173922445945153551073280000 : Int) = (-4569944390332034596097485733695343 : Int) * 5107705122938974405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4569944390332034596097485733695343) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (752229134563 : Int) * (4387485292126910894651211776 : Int) = (1975189830778167283323671875 : Int) * 1021541024587794881 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082P04AtanValue.hi) = N3.frac (1975189830778167283323671875) (4387485292126910894651211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4569944390332034596097485733695343 : Int) * 4387485292126910894651211776 + (1975189830778167283323671875 : Int) * 5615981173922445945153551073280000) * (5615981173922445945153551073280000 : Int) = (-2041701406935980473443185733695343 : Int) * 5615981173922445945153551073280000 * 4387485292126910894651211776 := rfl
  have hBridge77 : ((q11EdgeS003G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P04AtanValue.hi)) = N3.frac (-2041701406935980473443185733695343) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (224639246956897837806142042931200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-399729696906 : Int) * 224639246956897837806142042931200 ≤ (-81668056826953802083503530698161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166011071870799491094028971147264 rfl
  have hInt80 : (-81668056826953802083503530698161 : Int) * 1099511627776 < ((-399729696906 : Int)+1) * 224639246956897837806142042931200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58628175086098346712113071783935 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P04AtanValue.lo))) = N3.frac (-399729696906) 1099511627776 := root129_rdn_cert (-399729696906 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5615981173922445945153551073280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-399729694215 : Int)-1) * 5615981173922445945153551073280000 < (-2041701406935980473443185733695343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2102763976949792178285574547832831 rfl
  have hInt84 : (-2041701406935980473443185733695343 : Int) * 1099511627776 ≤ (-399729694215 : Int) * 5615981173922445945153551073280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3513217196972653766867976525447168 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P04AtanValue.hi))) = N3.frac (-399729694215) 1099511627776 := root129_rup_cert (-399729694215 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082P04.g.lo = N3.frac (-199864848453) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-399729696906 : Int) * 549755813888 = (-199864848453 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P04AtanValue.lo))) = q11EdgeS003G023082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082P04.g.hi = N3.frac (-399729694215) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-399729694215 : Int) * 1099511627776 = (-399729694215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P04AtanValue.hi))) = q11EdgeS003G023082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082P04.l.lo = N3.frac (541182987301) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (541182987301 : Int) * 1099511627776 = (541182987301 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.lo) = q11EdgeS003G023082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082P04.l.hi = N3.frac (541182988979) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (541182988979 : Int) * 1099511627776 = (541182988979 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P04LogValue.hi) = q11EdgeS003G023082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082P04.a.lo = N3.frac (376114567281) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (376114567281 : Int) * 274877906944 = (376114567281 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G023082P04AtanValue.lo = q11EdgeS003G023082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082P04.a.hi = N3.frac (752229134563) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (752229134563 : Int) * 549755813888 = (752229134563 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G023082P04AtanValue.hi = q11EdgeS003G023082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082P04_exact : edge (q11EdgeS003G023082X - pinnedEdge 4) q11EdgeS003G023082Y = q11EdgeS003G023082P04 := by
  rw [q11EdgeS003G023082P04U_exact]
  exact q11EdgeS003G023082P04AtU_exact

end Li2Lean.P0.Q11Data
end
