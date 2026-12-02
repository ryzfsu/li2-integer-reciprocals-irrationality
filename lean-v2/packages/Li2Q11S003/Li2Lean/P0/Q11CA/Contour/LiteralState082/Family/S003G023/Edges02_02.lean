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
def q11EdgeS003G023082P02U : Rat := ((9461970129065078841869 : Rat) / 5107705122938974405000)
def q11EdgeS003G023082P02LogArgument : Rat := ((92352960899341203142895520317861010307413161 : Rat) / 26088651622897043640572477753245104025000000)
def q11EdgeS003G023082P02AtanArgument : Rat := ((9461970129065078841869 : Rat) / 1680500573050000000000)
theorem q11EdgeS003G023082P02U_exact : q11EdgeS003G023082X - pinnedEdge 2 = q11EdgeS003G023082P02U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 32 - (16 : Int) * 5107705122938974405000) * (5107705122938974405000 : Int) = (9461970129065078841869 : Int) * 5107705122938974405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G023082X - pinnedEdge 2) = N3.frac (9461970129065078841869) (5107705122938974405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082P02U = N3.frac (9461970129065078841869) (5107705122938974405000) := rfl
  have hInt9 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9461970129065078841869 : Int) * 5107705122938974405000 = (9461970129065078841869 : Int) * 5107705122938974405000 := rfl
  have hBridge12 : (q11EdgeS003G023082X - pinnedEdge 2) = q11EdgeS003G023082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082P02LogArgument_exact : q11EdgeS003G023082P02U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082P02LogArgument := by
  have hBridge1 : q11EdgeS003G023082P02U = N3.frac (9461970129065078841869) (5107705122938974405000) := rfl
  have hInt2 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9461970129065078841869 : Int) * (9461970129065078841869 : Int) * (26088651622897043640572477753245104025000000 : Int) = (89528878723319824756593020317861010307413161 : Int) * 5107705122938974405000 * 5107705122938974405000 := rfl
  have hBridge6 : (q11EdgeS003G023082P02U * q11EdgeS003G023082P02U) = N3.frac (89528878723319824756593020317861010307413161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02U ^ 2) = (q11EdgeS003G023082P02U * q11EdgeS003G023082P02U) := pow_two q11EdgeS003G023082P02U
  have hBridge8 : (q11EdgeS003G023082P02U ^ 2) = N3.frac (89528878723319824756593020317861010307413161) (26088651622897043640572477753245104025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((89528878723319824756593020317861010307413161 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 26088651622897043640572477753245104025000000) * (26088651622897043640572477753245104025000000 : Int) = (92352960899341203142895520317861010307413161 : Int) * 26088651622897043640572477753245104025000000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082P02U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (92352960899341203142895520317861010307413161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082P02LogArgument = N3.frac (92352960899341203142895520317861010307413161) (26088651622897043640572477753245104025000000) := rfl
  have hInt23 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92352960899341203142895520317861010307413161 : Int) * 26088651622897043640572477753245104025000000 = (92352960899341203142895520317861010307413161 : Int) * 26088651622897043640572477753245104025000000 := rfl
  have hBridge26 : ((q11EdgeS003G023082P02U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082P02AtanArgument_exact : q11EdgeS003G023082P02U / q11EdgeS003G023082Y = q11EdgeS003G023082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G023082P02U = N3.frac (9461970129065078841869) (5107705122938974405000) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9461970129065078841869 : Int) * 1021541024587794881 * (1680500573050000000000 : Int) = (9461970129065078841869 : Int) * 5107705122938974405000 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082P02U / q11EdgeS003G023082Y) = N3.frac (9461970129065078841869) (1680500573050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082P02AtanArgument = N3.frac (9461970129065078841869) (1680500573050000000000) := rfl
  have hInt10 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9461970129065078841869 : Int) * 1680500573050000000000 = (9461970129065078841869 : Int) * 1680500573050000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082P02U / q11EdgeS003G023082Y) = q11EdgeS003G023082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082P02LogK : Int := 2
def q11EdgeS003G023082P02LogDown : Rat := ((486529333885 : Rat) / 549755813888)
def q11EdgeS003G023082P02LogUp : Rat := ((973058667771 : Rat) / 1099511627776)
def q11EdgeS003G023082P02LogY : Rat := ((-63226480003 : Rat) / 1036285147773)
theorem q11EdgeS003G023082P02LogK_exact : logRed q11EdgeS003G023082P02LogArgument = q11EdgeS003G023082P02LogK := by
  have hBridge1 : q11EdgeS003G023082P02LogArgument = N3.frac (92352960899341203142895520317861010307413161) (26088651622897043640572477753245104025000000) := rfl
  have hInt2 : (26088651622897043640572477753245104025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1070729366029581858844560748629135762036441 : Int) * 92352960899341203142895520317861010307413161 + (-3790346419740552674879685861477717850971845 : Int) * 26088651622897043640572477753245104025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082P02LogArgument.num = (92352960899341203142895520317861010307413161 : Int) ∧ q11EdgeS003G023082P02LogArgument.den = (26088651622897043640572477753245104025000000 : Nat) := N3.canonical hInt2 (1070729366029581858844560748629135762036441) (-3790346419740552674879685861477717850971845) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 92352960899341203142895520317861010307413161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (92352960899341203142895520317861010307413161 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 92352960899341203142895520317861010307413161 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26088651622897043640572477753245104025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26088651622897043640572477753245104025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26088651622897043640572477753245104025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104354606491588174562289911012980416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92352960899341203142895520317861010307413161 : Int) * 1 * (104354606491588174562289911012980416100000000 : Int) = (92352960899341203142895520317861010307413161 : Int) * 26088651622897043640572477753245104025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082P02LogArgument / pow2z (2 : Int)) = N3.frac (92352960899341203142895520317861010307413161) (104354606491588174562289911012980416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (104354606491588174562289911012980416100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104354606491588174562289911012980416099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (92352960899341203142895520317861010307413161 : Int) * 3 ≤ (4 : Int) * 104354606491588174562289911012980416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140359543268329088820473083098338633477760517 rfl
  have hBridge42 : (q11EdgeS003G023082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (104354606491588174562289911012980416100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104354606491588174562289911012980416099999999 rfl
  have hInt45 : (2 : Int) * 104354606491588174562289911012980416100000000 ≤ (92352960899341203142895520317861010307413161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68349669714847260304106738927622198722239483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G023082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G023082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 92352960899341203142895520317861010307413161 : Int) - (Nat.log2 26088651622897043640572477753245104025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G023082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G023082P02LogDown_exact : rdn (q11EdgeS003G023082P02LogArgument / pow2z q11EdgeS003G023082P02LogK) = q11EdgeS003G023082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G023082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P02LogArgument = N3.frac (92352960899341203142895520317861010307413161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104354606491588174562289911012980416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92352960899341203142895520317861010307413161 : Int) * 1 * (104354606491588174562289911012980416100000000 : Int) = (92352960899341203142895520317861010307413161 : Int) * 26088651622897043640572477753245104025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P02LogArgument / pow2z q11EdgeS003G023082P02LogK) = N3.frac (92352960899341203142895520317861010307413161) (104354606491588174562289911012980416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104354606491588174562289911012980416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (973058667770 : Int) * 104354606491588174562289911012980416100000000 ≤ (92352960899341203142895520317861010307413161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 544302603316983787265502261499713875559936 rfl
  have hInt18 : (92352960899341203142895520317861010307413161 : Int) * 1099511627776 < ((973058667770 : Int)+1) * 104354606491588174562289911012980416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103810303888271190775024408751480702224440063 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082P02LogArgument / pow2z q11EdgeS003G023082P02LogK)) = N3.frac (973058667770) 1099511627776 := root129_rdn_cert (973058667770 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P02LogDown = N3.frac (486529333885) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (973058667770 : Int) * 549755813888 = (486529333885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082P02LogArgument / pow2z q11EdgeS003G023082P02LogK)) = q11EdgeS003G023082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P02LogUp_exact : rup (q11EdgeS003G023082P02LogArgument / pow2z q11EdgeS003G023082P02LogK) = q11EdgeS003G023082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G023082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P02LogArgument = N3.frac (92352960899341203142895520317861010307413161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104354606491588174562289911012980416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92352960899341203142895520317861010307413161 : Int) * 1 * (104354606491588174562289911012980416100000000 : Int) = (92352960899341203142895520317861010307413161 : Int) * 26088651622897043640572477753245104025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P02LogArgument / pow2z q11EdgeS003G023082P02LogK) = N3.frac (92352960899341203142895520317861010307413161) (104354606491588174562289911012980416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104354606491588174562289911012980416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((973058667771 : Int)-1) * 104354606491588174562289911012980416100000000 < (92352960899341203142895520317861010307413161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544302603316983787265502261499713875559935 rfl
  have hInt18 : (92352960899341203142895520317861010307413161 : Int) * 1099511627776 ≤ (973058667771 : Int) * 104354606491588174562289911012980416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103810303888271190775024408751480702224440064 rfl
  have hBridge19 : (rup (q11EdgeS003G023082P02LogArgument / pow2z q11EdgeS003G023082P02LogK)) = N3.frac (973058667771) 1099511627776 := root129_rup_cert (973058667771 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P02LogUp = N3.frac (973058667771) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (973058667771 : Int) * 1099511627776 = (973058667771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082P02LogArgument / pow2z q11EdgeS003G023082P02LogK)) = q11EdgeS003G023082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P02LogY_exact : logCoordinate q11EdgeS003G023082P02LogDown = q11EdgeS003G023082P02LogY := by
  have hBridge1 : q11EdgeS003G023082P02LogDown = N3.frac (486529333885) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((486529333885 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-63226480003 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082P02LogDown - (1 : Rat)) = N3.frac (-63226480003) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((486529333885 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1036285147773 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082P02LogDown + (1 : Rat)) = N3.frac (1036285147773) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-63226480003 : Int) * 549755813888 * (1036285147773 : Int) = (-63226480003 : Int) * 549755813888 * (1036285147773 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082P02LogDown - (1 : Rat)) / (q11EdgeS003G023082P02LogDown + (1 : Rat))) = N3.frac (-63226480003) (1036285147773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082P02LogDown = ((q11EdgeS003G023082P02LogDown - (1 : Rat)) / (q11EdgeS003G023082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082P02LogDown = N3.frac (-63226480003) (1036285147773) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt23 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-63226480003 : Int) * 1036285147773 = (-63226480003 : Int) * 1036285147773 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082P02LogDown = q11EdgeS003G023082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082P02LogH0 : Rat := ((550545518610571244064901338964680783418956910874420827047280612015978699843337711042595661001066181497456192428031268406508 : Rat) / 549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865)
def q11EdgeS003G023082P02LogH1 : Rat := ((171058701855307913752411716650423440040458526139078704193797464002648145748411543349828749875979627 : Rat) / 512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185)
def q11EdgeS003G023082P02LogH2 : Rat := ((95614322231895085685274321674226909301175937591910455970594057695941457248 : Rat) / 476800137943533170017768225643182703395261140013338958008055115910767762265)
def q11EdgeS003G023082P02LogH3 : Rat := ((12722404489514040098893487446797695470355432744551 : Rat) / 88798947936851309983767579587681827487904673841757)
def q11EdgeS003G023082P02LogH4 : Rat := ((1316526030267346749486100 : Rat) / 11812755982443992915454819)
def q11EdgeS003G023082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P02LogP1 : Rat := ((3997587773569758880009 : Rat) / 1073886907494908446859529)
def q11EdgeS003G023082P02LogP2 : Rat := ((15980708007394421793888930241263110059840081 : Rat) / 1153233090088978051737241293346517240102658101841)
def q11EdgeS003G023082P02LogP3 : Rat := ((63884282943348284447699017504123646385975205886112198520207840729 : Rat) / 1238441916736449792253943443229045982844834129904776514306636664703292889)
def q11EdgeS003G023082P02LogP4 : Rat := ((255383028417600191088627830901930211223029297035406149141446028153168093004655294086561 : Rat) / 1329946560076172967102154383294156223424630107938974838422567804946732245063703163553597127589281)
def q11EdgeS003G023082P02LogP5 : Rat := ((1020916071979416810142880680579268749875800091312238744283946681237780445732407371095602205200524516058459049 : Rat) / 1428212198533692858491817365323703121276823846568417123393275291215518817978955859275315871617891648035201571447013108649)
def q11EdgeS003G023082P02LogP6 : Rat := ((4081201607185780545652022341129598399616261553895538547285219971157717627298672057124390217052220170282479491032422239928631251441 : Rat) / 1533738381129851640055909649287310323648995738290979674375506622318418896718485285879601801934921962718254479824107775001177559090385479717966321)
theorem q11EdgeS003G023082P02LogH6_exact : hsum (q11EdgeS003G023082P02LogY ^ 2) 6 0 = q11EdgeS003G023082P02LogH6 := by
  have hBridge1 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt2 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge6 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge8 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082P02LogH5_exact : hsum (q11EdgeS003G023082P02LogY ^ 2) 5 1 = q11EdgeS003G023082P02LogH5 := by
  have hBridge1 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt2 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge6 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge8 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3997587773569758880009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1073886907494908446859529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH6)) = q11EdgeS003G023082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P02LogY ^ 2) 5 0 q11EdgeS003G023082P02LogH6 q11EdgeS003G023082P02LogH5 q11EdgeS003G023082P02LogH6_exact hBridge32
theorem q11EdgeS003G023082P02LogH4_exact : hsum (q11EdgeS003G023082P02LogY ^ 2) 4 2 = q11EdgeS003G023082P02LogH4 := by
  have hBridge1 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt2 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge6 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge8 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P02LogH4 = N3.frac (1316526030267346749486100) (11812755982443992915454819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11812755982443992915454819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3997587773569758880009 : Int) * (1 : Int) * (11812755982443992915454819 : Int) = (3997587773569758880009 : Int) * 1073886907494908446859529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH5) = N3.frac (3997587773569758880009) (11812755982443992915454819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11812755982443992915454819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11812755982443992915454819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11812755982443992915454819 + (3997587773569758880009 : Int) * 9) * (11812755982443992915454819 : Int) = (1316526030267346749486100 : Int) * 9 * 11812755982443992915454819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH5)) = N3.frac (1316526030267346749486100) (11812755982443992915454819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11812755982443992915454819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11812755982443992915454819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1316526030267346749486100 : Int) * 11812755982443992915454819 = (1316526030267346749486100 : Int) * 11812755982443992915454819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH5)) = q11EdgeS003G023082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P02LogY ^ 2) 4 1 q11EdgeS003G023082P02LogH5 q11EdgeS003G023082P02LogH4 q11EdgeS003G023082P02LogH5_exact hBridge32
theorem q11EdgeS003G023082P02LogH3_exact : hsum (q11EdgeS003G023082P02LogY ^ 2) 3 3 = q11EdgeS003G023082P02LogH3 := by
  have hBridge1 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt2 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge6 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge8 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P02LogH3 = N3.frac (12722404489514040098893487446797695470355432744551) (88798947936851309983767579587681827487904673841757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P02LogH4 = N3.frac (1316526030267346749486100) (11812755982443992915454819) := rfl
  have hInt19 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11812755982443992915454819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12685563990978758569109654226811689641129239120251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3997587773569758880009 : Int) * (1316526030267346749486100 : Int) * (12685563990978758569109654226811689641129239120251 : Int) = (5262928362183075683404745712286547032313374900 : Int) * 1073886907494908446859529 * 11812755982443992915454819 := rfl
  have hBridge23 : ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH4) = N3.frac (5262928362183075683404745712286547032313374900) (12685563990978758569109654226811689641129239120251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12685563990978758569109654226811689641129239120251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88798947936851309983767579587681827487904673841757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12685563990978758569109654226811689641129239120251 + (5262928362183075683404745712286547032313374900 : Int) * 7) * (88798947936851309983767579587681827487904673841757 : Int) = (12722404489514040098893487446797695470355432744551 : Int) * 7 * 12685563990978758569109654226811689641129239120251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH4)) = N3.frac (12722404489514040098893487446797695470355432744551) (88798947936851309983767579587681827487904673841757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88798947936851309983767579587681827487904673841757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88798947936851309983767579587681827487904673841757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12722404489514040098893487446797695470355432744551 : Int) * 88798947936851309983767579587681827487904673841757 = (12722404489514040098893487446797695470355432744551 : Int) * 88798947936851309983767579587681827487904673841757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH4)) = q11EdgeS003G023082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P02LogY ^ 2) 3 2 q11EdgeS003G023082P02LogH4 q11EdgeS003G023082P02LogH3 q11EdgeS003G023082P02LogH4_exact hBridge32
theorem q11EdgeS003G023082P02LogH2_exact : hsum (q11EdgeS003G023082P02LogY ^ 2) 2 4 = q11EdgeS003G023082P02LogH2 := by
  have hBridge1 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt2 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge6 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge8 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P02LogH2 = N3.frac (95614322231895085685274321674226909301175937591910455970594057695941457248) (476800137943533170017768225643182703395261140013338958008055115910767762265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P02LogH3 = N3.frac (12722404489514040098893487446797695470355432744551) (88798947936851309983767579587681827487904673841757) := rfl
  have hInt19 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88798947936851309983767579587681827487904673841757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95360027588706634003553645128636540679052228002667791601611023182153552453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3997587773569758880009 : Int) * (12722404489514040098893487446797695470355432744551 : Int) * (95360027588706634003553645128636540679052228002667791601611023182153552453 : Int) = (50858928637690336344135309118073724424741917848532873796606902757580959 : Int) * 1073886907494908446859529 * 88798947936851309983767579587681827487904673841757 := rfl
  have hBridge23 : ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH3) = N3.frac (50858928637690336344135309118073724424741917848532873796606902757580959) (95360027588706634003553645128636540679052228002667791601611023182153552453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95360027588706634003553645128636540679052228002667791601611023182153552453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (476800137943533170017768225643182703395261140013338958008055115910767762265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 95360027588706634003553645128636540679052228002667791601611023182153552453 + (50858928637690336344135309118073724424741917848532873796606902757580959 : Int) * 5) * (476800137943533170017768225643182703395261140013338958008055115910767762265 : Int) = (95614322231895085685274321674226909301175937591910455970594057695941457248 : Int) * 5 * 95360027588706634003553645128636540679052228002667791601611023182153552453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH3)) = N3.frac (95614322231895085685274321674226909301175937591910455970594057695941457248) (476800137943533170017768225643182703395261140013338958008055115910767762265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (476800137943533170017768225643182703395261140013338958008055115910767762265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (476800137943533170017768225643182703395261140013338958008055115910767762265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95614322231895085685274321674226909301175937591910455970594057695941457248 : Int) * 476800137943533170017768225643182703395261140013338958008055115910767762265 = (95614322231895085685274321674226909301175937591910455970594057695941457248 : Int) * 476800137943533170017768225643182703395261140013338958008055115910767762265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH3)) = q11EdgeS003G023082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P02LogY ^ 2) 2 3 q11EdgeS003G023082P02LogH3 q11EdgeS003G023082P02LogH2 q11EdgeS003G023082P02LogH3_exact hBridge32
theorem q11EdgeS003G023082P02LogH1_exact : hsum (q11EdgeS003G023082P02LogY ^ 2) 1 5 = q11EdgeS003G023082P02LogH1 := by
  have hBridge1 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt2 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge6 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge8 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P02LogH1 = N3.frac (171058701855307913752411716650423440040458526139078704193797464002648145748411543349828749875979627) (512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P02LogH2 = N3.frac (95614322231895085685274321674226909301175937591910455970594057695941457248) (476800137943533170017768225643182703395261140013338958008055115910767762265) := rfl
  have hInt19 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (476800137943533170017768225643182703395261140013338958008055115910767762265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3997587773569758880009 : Int) * (95614322231895085685274321674226909301175937591910455970594057695941457248 : Int) * (512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185 : Int) = (382226645532382974301904127673391367630995620243599929567929034484174298569637360450451835355232 : Int) * 1073886907494908446859529 * 476800137943533170017768225643182703395261140013338958008055115910767762265 := rfl
  have hBridge23 : ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH2) = N3.frac (382226645532382974301904127673391367630995620243599929567929034484174298569637360450451835355232) (512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185 + (382226645532382974301904127673391367630995620243599929567929034484174298569637360450451835355232 : Int) * 3) * (512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185 : Int) = (171058701855307913752411716650423440040458526139078704193797464002648145748411543349828749875979627 : Int) * 3 * 512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH2)) = N3.frac (171058701855307913752411716650423440040458526139078704193797464002648145748411543349828749875979627) (512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (171058701855307913752411716650423440040458526139078704193797464002648145748411543349828749875979627 : Int) * 512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185 = (171058701855307913752411716650423440040458526139078704193797464002648145748411543349828749875979627 : Int) * 512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH2)) = q11EdgeS003G023082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P02LogY ^ 2) 1 4 q11EdgeS003G023082P02LogH2 q11EdgeS003G023082P02LogH1 q11EdgeS003G023082P02LogH2_exact hBridge32
theorem q11EdgeS003G023082P02LogH0_exact : hsum (q11EdgeS003G023082P02LogY ^ 2) 0 6 = q11EdgeS003G023082P02LogH0 := by
  have hBridge1 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt2 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge6 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge8 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P02LogH0 = N3.frac (550545518610571244064901338964680783418956910874420827047280612015978699843337711042595661001066181497456192428031268406508) (549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P02LogH1 = N3.frac (171058701855307913752411716650423440040458526139078704193797464002648145748411543349828749875979627) (512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185) := rfl
  have hInt19 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3997587773569758880009 : Int) * (171058701855307913752411716650423440040458526139078704193797464002648145748411543349828749875979627 : Int) * (549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865 : Int) = (683822175099493545551653315055081727379729945580234540869624898003954921439705221599050428177897003903587420931221576643 : Int) * 1073886907494908446859529 * 512029425629326592334329437568250146018482591556505312792688604904491914349525717968134894121873185 := rfl
  have hBridge23 : ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH1) = N3.frac (683822175099493545551653315055081727379729945580234540869624898003954921439705221599050428177897003903587420931221576643) (549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865 + (683822175099493545551653315055081727379729945580234540869624898003954921439705221599050428177897003903587420931221576643 : Int) * 1) * (549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865 : Int) = (550545518610571244064901338964680783418956910874420827047280612015978699843337711042595661001066181497456192428031268406508 : Int) * 1 * 549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH1)) = N3.frac (550545518610571244064901338964680783418956910874420827047280612015978699843337711042595661001066181497456192428031268406508) (549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (550545518610571244064901338964680783418956910874420827047280612015978699843337711042595661001066181497456192428031268406508 : Int) * 549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865 = (550545518610571244064901338964680783418956910874420827047280612015978699843337711042595661001066181497456192428031268406508 : Int) * 549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P02LogY ^ 2) * q11EdgeS003G023082P02LogH1)) = q11EdgeS003G023082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P02LogY ^ 2) 0 5 q11EdgeS003G023082P02LogH1 q11EdgeS003G023082P02LogH0 q11EdgeS003G023082P02LogH1_exact hBridge32
theorem q11EdgeS003G023082P02LogP0_exact : (q11EdgeS003G023082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P02LogP0 := by
  have hBridge1 : q11EdgeS003G023082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082P02LogP1_exact : (q11EdgeS003G023082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P02LogP1 := by
  have hBridge1 : q11EdgeS003G023082P02LogP1 = N3.frac (3997587773569758880009) (1073886907494908446859529) := rfl
  have hBridge2 : q11EdgeS003G023082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt4 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge8 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge10 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3997587773569758880009 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1 * 1073886907494908446859529 := rfl
  have hBridge15 : (q11EdgeS003G023082P02LogP0 * (q11EdgeS003G023082P02LogY ^ 2)) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3997587773569758880009 : Int) * 1073886907494908446859529 = (3997587773569758880009 : Int) * 1073886907494908446859529 := rfl
  have hBridge19 : (q11EdgeS003G023082P02LogP0 * (q11EdgeS003G023082P02LogY ^ 2)) = q11EdgeS003G023082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P02LogY ^ 2) 0 q11EdgeS003G023082P02LogP0 q11EdgeS003G023082P02LogP1 q11EdgeS003G023082P02LogP0_exact hBridge19
theorem q11EdgeS003G023082P02LogP2_exact : (q11EdgeS003G023082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P02LogP2 := by
  have hBridge1 : q11EdgeS003G023082P02LogP2 = N3.frac (15980708007394421793888930241263110059840081) (1153233090088978051737241293346517240102658101841) := rfl
  have hBridge2 : q11EdgeS003G023082P02LogP1 = N3.frac (3997587773569758880009) (1073886907494908446859529) := rfl
  have hBridge3 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt4 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge8 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge10 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge9.trans hBridge8
  have hInt11 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1153233090088978051737241293346517240102658101841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3997587773569758880009 : Int) * (3997587773569758880009 : Int) * (1153233090088978051737241293346517240102658101841 : Int) = (15980708007394421793888930241263110059840081 : Int) * 1073886907494908446859529 * 1073886907494908446859529 := rfl
  have hBridge15 : (q11EdgeS003G023082P02LogP1 * (q11EdgeS003G023082P02LogY ^ 2)) = N3.frac (15980708007394421793888930241263110059840081) (1153233090088978051737241293346517240102658101841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1153233090088978051737241293346517240102658101841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1153233090088978051737241293346517240102658101841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15980708007394421793888930241263110059840081 : Int) * 1153233090088978051737241293346517240102658101841 = (15980708007394421793888930241263110059840081 : Int) * 1153233090088978051737241293346517240102658101841 := rfl
  have hBridge19 : (q11EdgeS003G023082P02LogP1 * (q11EdgeS003G023082P02LogY ^ 2)) = q11EdgeS003G023082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P02LogY ^ 2) 1 q11EdgeS003G023082P02LogP1 q11EdgeS003G023082P02LogP2 q11EdgeS003G023082P02LogP1_exact hBridge19
theorem q11EdgeS003G023082P02LogP3_exact : (q11EdgeS003G023082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P02LogP3 := by
  have hBridge1 : q11EdgeS003G023082P02LogP3 = N3.frac (63884282943348284447699017504123646385975205886112198520207840729) (1238441916736449792253943443229045982844834129904776514306636664703292889) := rfl
  have hBridge2 : q11EdgeS003G023082P02LogP2 = N3.frac (15980708007394421793888930241263110059840081) (1153233090088978051737241293346517240102658101841) := rfl
  have hBridge3 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt4 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge8 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge10 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge9.trans hBridge8
  have hInt11 : (1153233090088978051737241293346517240102658101841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1238441916736449792253943443229045982844834129904776514306636664703292889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15980708007394421793888930241263110059840081 : Int) * (3997587773569758880009 : Int) * (1238441916736449792253943443229045982844834129904776514306636664703292889 : Int) = (63884282943348284447699017504123646385975205886112198520207840729 : Int) * 1153233090088978051737241293346517240102658101841 * 1073886907494908446859529 := rfl
  have hBridge15 : (q11EdgeS003G023082P02LogP2 * (q11EdgeS003G023082P02LogY ^ 2)) = N3.frac (63884282943348284447699017504123646385975205886112198520207840729) (1238441916736449792253943443229045982844834129904776514306636664703292889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1238441916736449792253943443229045982844834129904776514306636664703292889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1238441916736449792253943443229045982844834129904776514306636664703292889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63884282943348284447699017504123646385975205886112198520207840729 : Int) * 1238441916736449792253943443229045982844834129904776514306636664703292889 = (63884282943348284447699017504123646385975205886112198520207840729 : Int) * 1238441916736449792253943443229045982844834129904776514306636664703292889 := rfl
  have hBridge19 : (q11EdgeS003G023082P02LogP2 * (q11EdgeS003G023082P02LogY ^ 2)) = q11EdgeS003G023082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P02LogY ^ 2) 2 q11EdgeS003G023082P02LogP2 q11EdgeS003G023082P02LogP3 q11EdgeS003G023082P02LogP2_exact hBridge19
theorem q11EdgeS003G023082P02LogP4_exact : (q11EdgeS003G023082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P02LogP4 := by
  have hBridge1 : q11EdgeS003G023082P02LogP4 = N3.frac (255383028417600191088627830901930211223029297035406149141446028153168093004655294086561) (1329946560076172967102154383294156223424630107938974838422567804946732245063703163553597127589281) := rfl
  have hBridge2 : q11EdgeS003G023082P02LogP3 = N3.frac (63884282943348284447699017504123646385975205886112198520207840729) (1238441916736449792253943443229045982844834129904776514306636664703292889) := rfl
  have hBridge3 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt4 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge8 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge10 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge9.trans hBridge8
  have hInt11 : (1238441916736449792253943443229045982844834129904776514306636664703292889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1329946560076172967102154383294156223424630107938974838422567804946732245063703163553597127589281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63884282943348284447699017504123646385975205886112198520207840729 : Int) * (3997587773569758880009 : Int) * (1329946560076172967102154383294156223424630107938974838422567804946732245063703163553597127589281 : Int) = (255383028417600191088627830901930211223029297035406149141446028153168093004655294086561 : Int) * 1238441916736449792253943443229045982844834129904776514306636664703292889 * 1073886907494908446859529 := rfl
  have hBridge15 : (q11EdgeS003G023082P02LogP3 * (q11EdgeS003G023082P02LogY ^ 2)) = N3.frac (255383028417600191088627830901930211223029297035406149141446028153168093004655294086561) (1329946560076172967102154383294156223424630107938974838422567804946732245063703163553597127589281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1329946560076172967102154383294156223424630107938974838422567804946732245063703163553597127589281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1329946560076172967102154383294156223424630107938974838422567804946732245063703163553597127589281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (255383028417600191088627830901930211223029297035406149141446028153168093004655294086561 : Int) * 1329946560076172967102154383294156223424630107938974838422567804946732245063703163553597127589281 = (255383028417600191088627830901930211223029297035406149141446028153168093004655294086561 : Int) * 1329946560076172967102154383294156223424630107938974838422567804946732245063703163553597127589281 := rfl
  have hBridge19 : (q11EdgeS003G023082P02LogP3 * (q11EdgeS003G023082P02LogY ^ 2)) = q11EdgeS003G023082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P02LogY ^ 2) 3 q11EdgeS003G023082P02LogP3 q11EdgeS003G023082P02LogP4 q11EdgeS003G023082P02LogP3_exact hBridge19
theorem q11EdgeS003G023082P02LogP5_exact : (q11EdgeS003G023082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P02LogP5 := by
  have hBridge1 : q11EdgeS003G023082P02LogP5 = N3.frac (1020916071979416810142880680579268749875800091312238744283946681237780445732407371095602205200524516058459049) (1428212198533692858491817365323703121276823846568417123393275291215518817978955859275315871617891648035201571447013108649) := rfl
  have hBridge2 : q11EdgeS003G023082P02LogP4 = N3.frac (255383028417600191088627830901930211223029297035406149141446028153168093004655294086561) (1329946560076172967102154383294156223424630107938974838422567804946732245063703163553597127589281) := rfl
  have hBridge3 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt4 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge8 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge10 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge9.trans hBridge8
  have hInt11 : (1329946560076172967102154383294156223424630107938974838422567804946732245063703163553597127589281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1428212198533692858491817365323703121276823846568417123393275291215518817978955859275315871617891648035201571447013108649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (255383028417600191088627830901930211223029297035406149141446028153168093004655294086561 : Int) * (3997587773569758880009 : Int) * (1428212198533692858491817365323703121276823846568417123393275291215518817978955859275315871617891648035201571447013108649 : Int) = (1020916071979416810142880680579268749875800091312238744283946681237780445732407371095602205200524516058459049 : Int) * 1329946560076172967102154383294156223424630107938974838422567804946732245063703163553597127589281 * 1073886907494908446859529 := rfl
  have hBridge15 : (q11EdgeS003G023082P02LogP4 * (q11EdgeS003G023082P02LogY ^ 2)) = N3.frac (1020916071979416810142880680579268749875800091312238744283946681237780445732407371095602205200524516058459049) (1428212198533692858491817365323703121276823846568417123393275291215518817978955859275315871617891648035201571447013108649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1428212198533692858491817365323703121276823846568417123393275291215518817978955859275315871617891648035201571447013108649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1428212198533692858491817365323703121276823846568417123393275291215518817978955859275315871617891648035201571447013108649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1020916071979416810142880680579268749875800091312238744283946681237780445732407371095602205200524516058459049 : Int) * 1428212198533692858491817365323703121276823846568417123393275291215518817978955859275315871617891648035201571447013108649 = (1020916071979416810142880680579268749875800091312238744283946681237780445732407371095602205200524516058459049 : Int) * 1428212198533692858491817365323703121276823846568417123393275291215518817978955859275315871617891648035201571447013108649 := rfl
  have hBridge19 : (q11EdgeS003G023082P02LogP4 * (q11EdgeS003G023082P02LogY ^ 2)) = q11EdgeS003G023082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P02LogY ^ 2) 4 q11EdgeS003G023082P02LogP4 q11EdgeS003G023082P02LogP5 q11EdgeS003G023082P02LogP4_exact hBridge19
theorem q11EdgeS003G023082P02LogP6_exact : (q11EdgeS003G023082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P02LogP6 := by
  have hBridge1 : q11EdgeS003G023082P02LogP6 = N3.frac (4081201607185780545652022341129598399616261553895538547285219971157717627298672057124390217052220170282479491032422239928631251441) (1533738381129851640055909649287310323648995738290979674375506622318418896718485285879601801934921962718254479824107775001177559090385479717966321) := rfl
  have hBridge2 : q11EdgeS003G023082P02LogP5 = N3.frac (1020916071979416810142880680579268749875800091312238744283946681237780445732407371095602205200524516058459049) (1428212198533692858491817365323703121276823846568417123393275291215518817978955859275315871617891648035201571447013108649) := rfl
  have hBridge3 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hInt4 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge8 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge10 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge9.trans hBridge8
  have hInt11 : (1428212198533692858491817365323703121276823846568417123393275291215518817978955859275315871617891648035201571447013108649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1533738381129851640055909649287310323648995738290979674375506622318418896718485285879601801934921962718254479824107775001177559090385479717966321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1020916071979416810142880680579268749875800091312238744283946681237780445732407371095602205200524516058459049 : Int) * (3997587773569758880009 : Int) * (1533738381129851640055909649287310323648995738290979674375506622318418896718485285879601801934921962718254479824107775001177559090385479717966321 : Int) = (4081201607185780545652022341129598399616261553895538547285219971157717627298672057124390217052220170282479491032422239928631251441 : Int) * 1428212198533692858491817365323703121276823846568417123393275291215518817978955859275315871617891648035201571447013108649 * 1073886907494908446859529 := rfl
  have hBridge15 : (q11EdgeS003G023082P02LogP5 * (q11EdgeS003G023082P02LogY ^ 2)) = N3.frac (4081201607185780545652022341129598399616261553895538547285219971157717627298672057124390217052220170282479491032422239928631251441) (1533738381129851640055909649287310323648995738290979674375506622318418896718485285879601801934921962718254479824107775001177559090385479717966321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1533738381129851640055909649287310323648995738290979674375506622318418896718485285879601801934921962718254479824107775001177559090385479717966321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1533738381129851640055909649287310323648995738290979674375506622318418896718485285879601801934921962718254479824107775001177559090385479717966321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4081201607185780545652022341129598399616261553895538547285219971157717627298672057124390217052220170282479491032422239928631251441 : Int) * 1533738381129851640055909649287310323648995738290979674375506622318418896718485285879601801934921962718254479824107775001177559090385479717966321 = (4081201607185780545652022341129598399616261553895538547285219971157717627298672057124390217052220170282479491032422239928631251441 : Int) * 1533738381129851640055909649287310323648995738290979674375506622318418896718485285879601801934921962718254479824107775001177559090385479717966321 := rfl
  have hBridge19 : (q11EdgeS003G023082P02LogP5 * (q11EdgeS003G023082P02LogY ^ 2)) = q11EdgeS003G023082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P02LogY ^ 2) 5 q11EdgeS003G023082P02LogP5 q11EdgeS003G023082P02LogP6 q11EdgeS003G023082P02LogP5_exact hBridge19
def q11EdgeS003G023082P02LogPositive : QI := ⟨((21717370737 : Rat) / 17179869184), ((1389911727171 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082P02LogPositive_exact : logPos q11EdgeS003G023082P02LogArgument q11EdgeS003G023082P02LogK = q11EdgeS003G023082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082P02LogArgument q11EdgeS003G023082P02LogK q11EdgeS003G023082P02LogDown q11EdgeS003G023082P02LogUp q11EdgeS003G023082P02LogY q11EdgeS003G023082P02LogH0 q11EdgeS003G023082P02LogP6 q11EdgeS003G023082P02LogPositive
    q11EdgeS003G023082P02LogDown_exact q11EdgeS003G023082P02LogUp_exact q11EdgeS003G023082P02LogY_exact q11EdgeS003G023082P02LogH0_exact q11EdgeS003G023082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P02LogDown = N3.frac (486529333885) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G023082P02LogUp = N3.frac (973058667771) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082P02LogY = N3.frac (-63226480003) (1036285147773) := rfl
  have hBridge7 : q11EdgeS003G023082P02LogH0 = N3.frac (550545518610571244064901338964680783418956910874420827047280612015978699843337711042595661001066181497456192428031268406508) (549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865) := rfl
  have hBridge8 : q11EdgeS003G023082P02LogP6 = N3.frac (4081201607185780545652022341129598399616261553895538547285219971157717627298672057124390217052220170282479491032422239928631251441) (1533738381129851640055909649287310323648995738290979674375506622318418896718485285879601801934921962718254479824107775001177559090385479717966321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (486529333885 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486529333884 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1036285147773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1036285147772 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-63226480003 : Int) * 1 < (0 : Int) * 1036285147773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63226480002 rfl
  have hBridge16 : q11EdgeS003G023082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G023082P02LogY) = N3.frac (63226480003) (1036285147773) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-63226480003) (1036285147773))
  have hInt18 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-63226480003 : Int) * (550545518610571244064901338964680783418956910874420827047280612015978699843337711042595661001066181497456192428031268406508 : Int) * (569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645 : Int) = (-34809055223172547107276316942218314276117053096520221665511609151157878782118731020010466841498477886128482545919439008562803737059524 : Int) * 1036285147773 * 549861696435471750519349685649625701691577180928840592506410987117974744921898005820996610572888284493552605007100046829865 := rfl
  have hBridge22 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogH0) = N3.frac (-34809055223172547107276316942218314276117053096520221665511609151157878782118731020010466841498477886128482545919439008562803737059524) (569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-34809055223172547107276316942218314276117053096520221665511609151157878782118731020010466841498477886128482545919439008562803737059524 : Int) * (569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645 : Int) = (-69618110446345094214552633884436628552234106193040443331023218302315757564237462040020933682996955772256965091838878017125607474119048 : Int) * 1 * 569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogH0)) = N3.frac (-69618110446345094214552633884436628552234106193040443331023218302315757564237462040020933682996955772256965091838878017125607474119048) (569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1533738381129851640055909649287310323648995738290979674375506622318418896718485285879601801934921962718254479824107775001177559090385479717966321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1589390304934270101516904736893636982876308005237915106333161301600982826245631149258469303604527683464709540389144772664973522070991556313066223320522153133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63226480003 : Int) * (4081201607185780545652022341129598399616261553895538547285219971157717627298672057124390217052220170282479491032422239928631251441 : Int) * (1589390304934270101516904736893636982876308005237915106333161301600982826245631149258469303604527683464709540389144772664973522070991556313066223320522153133 : Int) = (258040011804943214775614019147939797644758364010993974710844630443859670321520095728230131742021028203118444401019062577500071966395251434323 : Int) * 1036285147773 * 1533738381129851640055909649287310323648995738290979674375506622318418896718485285879601801934921962718254479824107775001177559090385479717966321 := rfl
  have hBridge32 : ((-q11EdgeS003G023082P02LogY) * q11EdgeS003G023082P02LogP6) = N3.frac (258040011804943214775614019147939797644758364010993974710844630443859670321520095728230131742021028203118444401019062577500071966395251434323) (1589390304934270101516904736893636982876308005237915106333161301600982826245631149258469303604527683464709540389144772664973522070991556313066223320522153133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1036285147773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-63226480003 : Int) * (-63226480003 : Int) * (1073886907494908446859529 : Int) = (3997587773569758880009 : Int) * 1036285147773 * 1036285147773 := rfl
  have hBridge37 : (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) = N3.frac (3997587773569758880009) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G023082P02LogY ^ 2) = (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogY) := pow_two q11EdgeS003G023082P02LogY
  have hBridge39 : (q11EdgeS003G023082P02LogY ^ 2) = N3.frac (3997587773569758880009) (1073886907494908446859529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1073886907494908446859529 - (3997587773569758880009 : Int) * 1) * (1073886907494908446859529 : Int) = (1069889319721338687979520 : Int) * 1 * 1073886907494908446859529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G023082P02LogY ^ 2)) = N3.frac (1069889319721338687979520) (1073886907494908446859529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1589390304934270101516904736893636982876308005237915106333161301600982826245631149258469303604527683464709540389144772664973522070991556313066223320522153133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1073886907494908446859529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1583473734757195218519501341760515932401681295177298019727842696766083141124050790530721260296111643407777800562691135120196175974462777870887105254695895040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1069889319721338687979520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (258040011804943214775614019147939797644758364010993974710844630443859670321520095728230131742021028203118444401019062577500071966395251434323 : Int) * 1073886907494908446859529 * (1583473734757195218519501341760515932401681295177298019727842696766083141124050790530721260296111643407777800562691135120196175974462777870887105254695895040 : Int) = (258040011804943214775614019147939797644758364010993974710844630443859670321520095728230131742021028203118444401019062577500071966395251434323 : Int) * 1589390304934270101516904736893636982876308005237915106333161301600982826245631149258469303604527683464709540389144772664973522070991556313066223320522153133 * (1069889319721338687979520 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G023082P02LogY) * q11EdgeS003G023082P02LogP6) / ((1 : Rat) - (q11EdgeS003G023082P02LogY ^ 2))) = N3.frac (258040011804943214775614019147939797644758364010993974710844630443859670321520095728230131742021028203118444401019062577500071966395251434323) (1583473734757195218519501341760515932401681295177298019727842696766083141124050790530721260296111643407777800562691135120196175974462777870887105254695895040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1583473734757195218519501341760515932401681295177298019727842696766083141124050790530721260296111643407777800562691135120196175974462777870887105254695895040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (791736867378597609259750670880257966200840647588649009863921348383041570562025395265360630148055821703888900281345567560098087987231388935443552627347947520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (258040011804943214775614019147939797644758364010993974710844630443859670321520095728230131742021028203118444401019062577500071966395251434323 : Int) * (791736867378597609259750670880257966200840647588649009863921348383041570562025395265360630148055821703888900281345567560098087987231388935443552627347947520 : Int) = (258040011804943214775614019147939797644758364010993974710844630443859670321520095728230131742021028203118444401019062577500071966395251434323 : Int) * 1 * 1583473734757195218519501341760515932401681295177298019727842696766083141124050790530721260296111643407777800562691135120196175974462777870887105254695895040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G023082P02LogY) * q11EdgeS003G023082P02LogP6) / ((1 : Rat) - (q11EdgeS003G023082P02LogY ^ 2)))) = N3.frac (258040011804943214775614019147939797644758364010993974710844630443859670321520095728230131742021028203118444401019062577500071966395251434323) (791736867378597609259750670880257966200840647588649009863921348383041570562025395265360630148055821703888900281345567560098087987231388935443552627347947520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G023082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G023082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G023082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G023082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((973058667771 : Int) * 549755813888 - (486529333885 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G023082P02LogUp - q11EdgeS003G023082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (973058667770 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (486529333885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (973058667770 : Int) = (1 : Int) * 1099511627776 * (486529333885 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G023082P02LogUp - q11EdgeS003G023082P02LogDown) / q11EdgeS003G023082P02LogDown) = N3.frac (1) (973058667770) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (791736867378597609259750670880257966200840647588649009863921348383041570562025395265360630148055821703888900281345567560098087987231388935443552627347947520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8709105541164573701857257379682837628209247123475139108503134832213457276182279347918966931628614038742777903094801243161078967859545278289879078900827422720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-69618110446345094214552633884436628552234106193040443331023218302315757564237462040020933682996955772256965091838878017125607474119048 : Int) * 791736867378597609259750670880257966200840647588649009863921348383041570562025395265360630148055821703888900281345567560098087987231388935443552627347947520 - (258040011804943214775614019147939797644758364010993974710844630443859670321520095728230131742021028203118444401019062577500071966395251434323 : Int) * 569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645) * (8709105541164573701857257379682837628209247123475139108503134832213457276182279347918966931628614038742777903094801243161078967859545278289879078900827422720 : Int) = (-1064052468938933914685536184522460662097575300487836234231678924235980557743531988578774213254320088575756687060458205780882977625847000992814596048609576081 : Int) * 569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645 * 791736867378597609259750670880257966200840647588649009863921348383041570562025395265360630148055821703888900281345567560098087987231388935443552627347947520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P02LogY) * q11EdgeS003G023082P02LogP6) / ((1 : Rat) - (q11EdgeS003G023082P02LogY ^ 2))))) = N3.frac (-1064052468938933914685536184522460662097575300487836234231678924235980557743531988578774213254320088575756687060458205780882977625847000992814596048609576081) (8709105541164573701857257379682837628209247123475139108503134832213457276182279347918966931628614038742777903094801243161078967859545278289879078900827422720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G023082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8709105541164573701857257379682837628209247123475139108503134832213457276182279347918966931628614038742777903094801243161078967859545278289879078900827422720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (830565027348000879464841592758449328251766884181512747621835215779634215944507536689659779703961757540014066991310238185985466752962615803707034959872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1064052468938933914685536184522460662097575300487836234231678924235980557743531988578774213254320088575756687060458205780882977625847000992814596048609576081 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8709105541164573701857257379682837628209247123475139108503134832213457276182279347918966931628614038742777903094801243161078967859545278289879078900827422720) * (830565027348000879464841592758449328251766884181512747621835215779634215944507536689659779703961757540014066991310238185985466752962615803707034959872000000000000000000000 : Int) = (1049931662862349322699443259240242186808748933480869988293786323625268203640498507537094139958816817769787650493801202791153642177997124302334153576993742587885798849538623 : Int) * 8709105541164573701857257379682837628209247123475139108503134832213457276182279347918966931628614038742777903094801243161078967859545278289879078900827422720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P02LogY) * q11EdgeS003G023082P02LogP6) / ((1 : Rat) - (q11EdgeS003G023082P02LogY ^ 2))))) + ((q11EdgeS003G023082P02LogK : Rat) * L2.lo)) = N3.frac (1049931662862349322699443259240242186808748933480869988293786323625268203640498507537094139958816817769787650493801202791153642177997124302334153576993742587885798849538623) (830565027348000879464841592758449328251766884181512747621835215779634215944507536689659779703961757540014066991310238185985466752962615803707034959872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (791736867378597609259750670880257966200840647588649009863921348383041570562025395265360630148055821703888900281345567560098087987231388935443552627347947520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (82943862296805463827211975044598453601992829747382277223839379354413878820783612837323494586939181321359789553283821363438847312948050269427419799055499264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-69618110446345094214552633884436628552234106193040443331023218302315757564237462040020933682996955772256965091838878017125607474119048 : Int) * 791736867378597609259750670880257966200840647588649009863921348383041570562025395265360630148055821703888900281345567560098087987231388935443552627347947520 + (258040011804943214775614019147939797644758364010993974710844630443859670321520095728230131742021028203118444401019062577500071966395251434323 : Int) * 569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645) * (82943862296805463827211975044598453601992829747382277223839379354413878820783612837323494586939181321359789553283821363438847312948050269427419799055499264 : Int) = (-10133833037513602264812156912111767605610990912497981424263530308271780182492021177771687045830610166789127262836549877858153859109240914202203193838838295 : Int) * 569813509345345310345911278489283467779594875008278330803066986235421257925871056305845486773657670083821625745531771743281871714640645 * 791736867378597609259750670880257966200840647588649009863921348383041570562025395265360630148055821703888900281345567560098087987231388935443552627347947520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P02LogY) * q11EdgeS003G023082P02LogP6) / ((1 : Rat) - (q11EdgeS003G023082P02LogY ^ 2))))) = N3.frac (-10133833037513602264812156912111767605610990912497981424263530308271780182492021177771687045830610166789127262836549877858153859109240914202203193838838295) (82943862296805463827211975044598453601992829747382277223839379354413878820783612837323494586939181321359789553283821363438847312948050269427419799055499264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (82943862296805463827211975044598453601992829747382277223839379354413878820783612837323494586939181321359789553283821363438847312948050269427419799055499264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (973058667770 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2903035180388191233952419126560945876069749041158379702834378277404485758727426449306322310542871346247592634364933747720359655953181759429959692966942474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10133833037513602264812156912111767605610990912497981424263530308271780182492021177771687045830610166789127262836549877858153859109240914202203193838838295 : Int) * 973058667770 + (1 : Int) * 82943862296805463827211975044598453601992829747382277223839379354413878820783612837323494586939181321359789553283821363438847312948050269427419799055499264) * (2903035180388191233952419126560945876069749041158379702834378277404485758727426449306322310542871346247592634364933747720359655953181759429959692966942474240 : Int) = (-354684156309992666986572846160544052846680732795380643137708420937243028371368957347479770286635523835398275993035196705576812174022569463927794890288671013 : Int) * 82943862296805463827211975044598453601992829747382277223839379354413878820783612837323494586939181321359789553283821363438847312948050269427419799055499264 * 973058667770 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P02LogY) * q11EdgeS003G023082P02LogP6) / ((1 : Rat) - (q11EdgeS003G023082P02LogY ^ 2))))) + ((q11EdgeS003G023082P02LogUp - q11EdgeS003G023082P02LogDown) / q11EdgeS003G023082P02LogDown)) = N3.frac (-354684156309992666986572846160544052846680732795380643137708420937243028371368957347479770286635523835398275993035196705576812174022569463927794890288671013) (2903035180388191233952419126560945876069749041158379702834378277404485758727426449306322310542871346247592634364933747720359655953181759429959692966942474240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G023082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2903035180388191233952419126560945876069749041158379702834378277404485758727426449306322310542871346247592634364933747720359655953181759429959692966942474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (276855009116000293154947197586149776083922294727170915873945071926544738648169178896553259901320585846671355663770079395328488917654205267902344986624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-354684156309992666986572846160544052846680732795380643137708420937243028371368957347479770286635523835398275993035196705576812174022569463927794890288671013 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2903035180388191233952419126560945876069749041158379702834378277404485758727426449306322310542871346247592634364933747720359655953181759429959692966942474240) * (276855009116000293154947197586149776083922294727170915873945071926544738648169178896553259901320585846671355663770079395328488917654205267902344986624000000000000000000000 : Int) = (349977220954401141730376879600973751186146889800943605694021385081230610842762788664274917156262115188062297407356603747081925453005600649890796137649553930820756031746539 : Int) * 2903035180388191233952419126560945876069749041158379702834378277404485758727426449306322310542871346247592634364933747720359655953181759429959692966942474240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P02LogY) * q11EdgeS003G023082P02LogP6) / ((1 : Rat) - (q11EdgeS003G023082P02LogY ^ 2))))) + ((q11EdgeS003G023082P02LogUp - q11EdgeS003G023082P02LogDown) / q11EdgeS003G023082P02LogDown)) + ((q11EdgeS003G023082P02LogK : Rat) * L2.hi)) = N3.frac (349977220954401141730376879600973751186146889800943605694021385081230610842762788664274917156262115188062297407356603747081925453005600649890796137649553930820756031746539) (276855009116000293154947197586149776083922294727170915873945071926544738648169178896553259901320585846671355663770079395328488917654205267902344986624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (830565027348000879464841592758449328251766884181512747621835215779634215944507536689659779703961757540014066991310238185985466752962615803707034959872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1389911727168 : Int) * 830565027348000879464841592758449328251766884181512747621835215779634215944507536689659779703961757540014066991310238185985466752962615803707034959872000000000000000000000 ≤ (1049931662862349322699443259240242186808748933480869988293786323625268203640498507537094139958816817769787650493801202791153642177997124302334153576993742587885798849538623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 747094255835002653769052606730726709223105523452796321388007266640008374690828912433566754401782905393860274243488377283757960440776137571713765170153431450319481311592448 rfl
  have hInt115 : (1049931662862349322699443259240242186808748933480869988293786323625268203640498507537094139958816817769787650493801202791153642177997124302334153576993742587885798849538623 : Int) * 1099511627776 < ((1389911727168 : Int)+1) * 830565027348000879464841592758449328251766884181512747621835215779634215944507536689659779703961757540014066991310238185985466752962615803707034959872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83470771512998225695788986027722619028661360728716426233827949139625841253678624256093025302178852146153792747821860902227506312186478231993269789718568549680518688407551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P02LogY) * q11EdgeS003G023082P02LogP6) / ((1 : Rat) - (q11EdgeS003G023082P02LogY ^ 2))))) + ((q11EdgeS003G023082P02LogK : Rat) * L2.lo))) = N3.frac (1389911727168) 1099511627776 := root129_rdn_cert (1389911727168 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (276855009116000293154947197586149776083922294727170915873945071926544738648169178896553259901320585846671355663770079395328488917654205267902344986624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1389911727171 : Int)-1) * 276855009116000293154947197586149776083922294727170915873945071926544738648169178896553259901320585846671355663770079395328488917654205267902344986624000000000000000000000 < (349977220954401141730376879600973751186146889800943605694021385081230610842762788664274917156262115188062297407356603747081925453005600649890796137649553930820756031746539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8353274020576368905528374215982054163284907266390378884313848211834554828938711910907984123948239660851097128019603819513813482171854695880413742948760152607428144267263 rfl
  have hInt119 : (349977220954401141730376879600973751186146889800943605694021385081230610842762788664274917156262115188062297407356603747081925453005600649890796137649553930820756031746539 : Int) * 1099511627776 ≤ (1389911727171 : Int) * 276855009116000293154947197586149776083922294727170915873945071926544738648169178896553259901320585846671355663770079395328488917654205267902344986624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268501735095423924249418823370167721920637387460780536989631223714710183819230466985645275777372346185820258535750475575814675435482350572021931243675239847392571855732736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P02LogY) * q11EdgeS003G023082P02LogP6) / ((1 : Rat) - (q11EdgeS003G023082P02LogY ^ 2))))) + ((q11EdgeS003G023082P02LogUp - q11EdgeS003G023082P02LogDown) / q11EdgeS003G023082P02LogDown)) + ((q11EdgeS003G023082P02LogK : Rat) * L2.hi))) = N3.frac (1389911727171) 1099511627776 := root129_rup_cert (1389911727171 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G023082P02LogPositive.lo = N3.frac (21717370737) (17179869184) := rfl
  have hBridge122 : q11EdgeS003G023082P02LogPositive.hi = N3.frac (1389911727171) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1389911727168 : Int) * 17179869184 = (21717370737 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P02LogY) * q11EdgeS003G023082P02LogP6) / ((1 : Rat) - (q11EdgeS003G023082P02LogY ^ 2))))) + ((q11EdgeS003G023082P02LogK : Rat) * L2.lo))) = q11EdgeS003G023082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1389911727171 : Int) * 1099511627776 = (1389911727171 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G023082P02LogY * q11EdgeS003G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P02LogY) * q11EdgeS003G023082P02LogP6) / ((1 : Rat) - (q11EdgeS003G023082P02LogY ^ 2))))) + ((q11EdgeS003G023082P02LogUp - q11EdgeS003G023082P02LogDown) / q11EdgeS003G023082P02LogDown)) + ((q11EdgeS003G023082P02LogK : Rat) * L2.hi))) = q11EdgeS003G023082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G023082P02LogValue : QI := ⟨((21717370737 : Rat) / 17179869184), ((1389911727171 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082P02LogValue_exact : logI q11EdgeS003G023082P02LogArgument = q11EdgeS003G023082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082P02LogArgument q11EdgeS003G023082P02LogK q11EdgeS003G023082P02LogPositive q11EdgeS003G023082P02LogValue q11EdgeS003G023082P02LogK_exact q11EdgeS003G023082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P02LogArgument = N3.frac (92352960899341203142895520317861010307413161) (26088651622897043640572477753245104025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt7 : (0 : Int) * 26088651622897043640572477753245104025000000 < (92352960899341203142895520317861010307413161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92352960899341203142895520317861010307413160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P02LogPositive.lo = N3.frac (21717370737) (17179869184) := rfl
  have hBridge10 : q11EdgeS003G023082P02LogPositive.hi = N3.frac (1389911727171) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G023082P02LogValue.lo = N3.frac (21717370737) (17179869184) := rfl
  have hBridge12 : q11EdgeS003G023082P02LogValue.hi = N3.frac (1389911727171) (1099511627776) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (21717370737 : Int) * 17179869184 = (21717370737 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS003G023082P02LogPositive.lo = q11EdgeS003G023082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1389911727171 : Int) * 1099511627776 = (1389911727171 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G023082P02LogPositive.hi = q11EdgeS003G023082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082P02AtanMagnitude : Rat := ((9461970129065078841869 : Rat) / 1680500573050000000000)
def q11EdgeS003G023082P02AtanReduced : Rat := ((1680500573050000000000 : Rat) / 9461970129065078841869)
def q11EdgeS003G023082P02AtanRatio : Rat := ((-2739967836865078841869 : Rat) / 39528381089310315367476)
def q11EdgeS003G023082P02AtanDown : Rat := ((-76214264621 : Rat) / 1099511627776)
def q11EdgeS003G023082P02AtanUp : Rat := ((-19053566155 : Rat) / 274877906944)
def q11EdgeS003G023082P02AtanIndex : Nat := 1
theorem q11EdgeS003G023082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082P02AtanArgument = q11EdgeS003G023082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082P02AtanArgument = N3.frac (9461970129065078841869) (1680500573050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (0 : Int) * 1680500573050000000000 ≤ (9461970129065078841869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9461970129065078841869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082P02AtanMagnitude = N3.frac (9461970129065078841869) (1680500573050000000000) := rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9461970129065078841869 : Int) * 1680500573050000000000 = (9461970129065078841869 : Int) * 1680500573050000000000 := rfl
  have hBridge11 : q11EdgeS003G023082P02AtanArgument = q11EdgeS003G023082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082P02AtanMagnitude = q11EdgeS003G023082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G023082P02AtanMagnitude = N3.frac (9461970129065078841869) (1680500573050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (1 : Int) * 1680500573050000000000 < (9461970129065078841869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7781469556015078841868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9461970129065078841869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9461970129065078841869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1680500573050000000000 * (9461970129065078841869 : Int) = (1680500573050000000000 : Int) * 1 * (9461970129065078841869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082P02AtanMagnitude) = N3.frac (1680500573050000000000) (9461970129065078841869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082P02AtanReduced = N3.frac (1680500573050000000000) (9461970129065078841869) := rfl
  have hInt14 : (9461970129065078841869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9461970129065078841869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1680500573050000000000 : Int) * 9461970129065078841869 = (1680500573050000000000 : Int) * 9461970129065078841869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082P02AtanMagnitude) = q11EdgeS003G023082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082P02AtanIndex_exact : atIdx q11EdgeS003G023082P02AtanReduced = q11EdgeS003G023082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G023082P02AtanReduced = N3.frac (1680500573050000000000) (9461970129065078841869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9461970129065078841869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9461970129065078841868 rfl
  have hInt12 : (1 : Int) * 9461970129065078841869 ≤ (1680500573050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3982034455334921158131 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G023082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9461970129065078841869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9461970129065078841868 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1680500573050000000000 : Int) * 8 < (3 : Int) * 9461970129065078841869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14941905802795236525606 rfl
  have hBridge25 : q11EdgeS003G023082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G023082P02AtanIndex]
theorem q11EdgeS003G023082P02AtanRatio_exact : (q11EdgeS003G023082P02AtanReduced - (q11EdgeS003G023082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082P02AtanReduced * ((q11EdgeS003G023082P02AtanIndex : Rat) / 4)) = q11EdgeS003G023082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G023082P02AtanReduced = N3.frac (1680500573050000000000) (9461970129065078841869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G023082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G023082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G023082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9461970129065078841869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37847880516260315367476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1680500573050000000000 : Int) * 4 - (1 : Int) * 9461970129065078841869) * (37847880516260315367476 : Int) = (-2739967836865078841869 : Int) * 9461970129065078841869 * 4 := rfl
  have hBridge16 : (q11EdgeS003G023082P02AtanReduced - ((q11EdgeS003G023082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2739967836865078841869) (37847880516260315367476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9461970129065078841869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9461970129065078841869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1680500573050000000000 : Int) * (1 : Int) * (9461970129065078841869 : Int) = (420125143262500000000 : Int) * 9461970129065078841869 * 4 := rfl
  have hBridge22 : (q11EdgeS003G023082P02AtanReduced * ((q11EdgeS003G023082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (420125143262500000000) (9461970129065078841869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9461970129065078841869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9461970129065078841869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9461970129065078841869 + (420125143262500000000 : Int) * 1) * (9461970129065078841869 : Int) = (9882095272327578841869 : Int) * 1 * 9461970129065078841869 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082P02AtanReduced * ((q11EdgeS003G023082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9882095272327578841869) (9461970129065078841869) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37847880516260315367476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9461970129065078841869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39528381089310315367476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9882095272327578841869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2739967836865078841869 : Int) * 9461970129065078841869 * (39528381089310315367476 : Int) = (-2739967836865078841869 : Int) * 37847880516260315367476 * (9882095272327578841869 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082P02AtanReduced - ((q11EdgeS003G023082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P02AtanReduced * ((q11EdgeS003G023082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2739967836865078841869) (39528381089310315367476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082P02AtanRatio = N3.frac (-2739967836865078841869) (39528381089310315367476) := rfl
  have hInt35 : (39528381089310315367476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39528381089310315367476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2739967836865078841869 : Int) * 39528381089310315367476 = (-2739967836865078841869 : Int) * 39528381089310315367476 := rfl
  have hBridge38 : ((q11EdgeS003G023082P02AtanReduced - ((q11EdgeS003G023082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P02AtanReduced * ((q11EdgeS003G023082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082P02AtanDown_exact : rdn q11EdgeS003G023082P02AtanRatio = q11EdgeS003G023082P02AtanDown := by
  have hBridge1 : q11EdgeS003G023082P02AtanRatio = N3.frac (-2739967836865078841869) (39528381089310315367476) := rfl
  have hInt2 : 0 < (39528381089310315367476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-76214264621 : Int) * 39528381089310315367476 ≤ (-2739967836865078841869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15020151487817628713252 rfl
  have hInt4 : (-2739967836865078841869 : Int) * 1099511627776 < ((-76214264621 : Int)+1) * 39528381089310315367476 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24508229601492686654223 rfl
  have hBridge5 : (rdn q11EdgeS003G023082P02AtanRatio) = N3.frac (-76214264621) 1099511627776 := root129_rdn_cert (-76214264621 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76214264621 : Int) * 1099511627776 = (-76214264621 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082P02AtanRatio) = q11EdgeS003G023082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082P02AtanUp_exact : rup q11EdgeS003G023082P02AtanRatio = q11EdgeS003G023082P02AtanUp := by
  have hBridge1 : q11EdgeS003G023082P02AtanRatio = N3.frac (-2739967836865078841869) (39528381089310315367476) := rfl
  have hInt2 : 0 < (39528381089310315367476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-76214264620 : Int)-1) * 39528381089310315367476 < (-2739967836865078841869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15020151487817628713251 rfl
  have hInt4 : (-2739967836865078841869 : Int) * 1099511627776 ≤ (-76214264620 : Int) * 39528381089310315367476 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24508229601492686654224 rfl
  have hBridge5 : (rup q11EdgeS003G023082P02AtanRatio) = N3.frac (-76214264620) 1099511627776 := root129_rup_cert (-76214264620 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P02AtanUp = N3.frac (-19053566155) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76214264620 : Int) * 274877906944 = (-19053566155 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082P02AtanRatio) = q11EdgeS003G023082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082P02AtanH0 : Rat := ((812109706330690367712895965115730820616331662423032723675252200002525078795244432717394342514263889256820767033709543909863 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G023082P02AtanH1 : Rat := ((223634284741380994611432524817586059497306025801964416020977980690500298861618008154546581724344497 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G023082P02AtanH2 : Rat := ((110930768631343728564758243057362342690160796017239518105689182312227692663 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G023082P02AtanH3 : Rat := ((13104552688949139963420155305238636763786908484845 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G023082P02AtanH4 : Rat := ((1204173317143222055573197 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G023082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P02AtanP1 : Rat := ((5808614131719812273641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G023082P02AtanP2 : Rat := ((33739998131215108650194832551226225863396881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G023082P02AtanP3 : Rat := ((195982629949176137073695078671779025884252224879204518192157913721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G023082P02AtanP4 : Rat := ((1138387473894399024072117437859850287612567870805616916897428061842616526262624120528161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G023082P02AtanP5 : Rat := ((6612453568235825048846272406896883121469838356192359034474070776880554497243380841318904024519434591178504201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G023082P02AtanP6 : Rat := ((38409191241795711356469595715056152384321179495166189570847175635838705338370649651241220224583777993493266870839446761607280065841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G023082P02AtanH6_exact : hsum (-q11EdgeS003G023082P02AtanDown ^ 2) 6 0 = q11EdgeS003G023082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76214264621 : Int) * (-76214264621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02AtanDown ^ 2) = (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) := pow_two q11EdgeS003G023082P02AtanDown
  have hBridge8 : (q11EdgeS003G023082P02AtanDown ^ 2) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P02AtanDown ^ 2)) = N3.frac (-5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082P02AtanH5_exact : hsum (-q11EdgeS003G023082P02AtanDown ^ 2) 5 1 = q11EdgeS003G023082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76214264621 : Int) * (-76214264621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02AtanDown ^ 2) = (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) := pow_two q11EdgeS003G023082P02AtanDown
  have hBridge8 : (q11EdgeS003G023082P02AtanDown ^ 2) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P02AtanDown ^ 2)) = N3.frac (-5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5808614131719812273641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH6)) = q11EdgeS003G023082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P02AtanDown ^ 2) 5 0 q11EdgeS003G023082P02AtanH6 q11EdgeS003G023082P02AtanH5 q11EdgeS003G023082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2bb5e23cc1abc49e : q11EdgeS003G023082P02AtanH4 = N3.frac (1204173317143222055573197) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanH4_exact : hsum (-q11EdgeS003G023082P02AtanDown ^ 2) 4 2 = q11EdgeS003G023082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76214264621 : Int) * (-76214264621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02AtanDown ^ 2) = (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) := pow_two q11EdgeS003G023082P02AtanDown
  have hBridge8 : (q11EdgeS003G023082P02AtanDown ^ 2) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P02AtanDown ^ 2)) = N3.frac (-5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P02AtanH4 = N3.frac (1204173317143222055573197) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2bb5e23cc1abc49e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5808614131719812273641 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-528055830156346570331 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH5) = N3.frac (-528055830156346570331) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-528055830156346570331 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1204173317143222055573197 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH5)) = N3.frac (1204173317143222055573197) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1204173317143222055573197 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1204173317143222055573197 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH5)) = q11EdgeS003G023082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P02AtanDown ^ 2) 4 1 q11EdgeS003G023082P02AtanH5 q11EdgeS003G023082P02AtanH4 q11EdgeS003G023082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8ce30c4aaeea446f : q11EdgeS003G023082P02AtanH3 = N3.frac (13104552688949139963420155305238636763786908484845) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanH3_exact : hsum (-q11EdgeS003G023082P02AtanDown ^ 2) 3 3 = q11EdgeS003G023082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76214264621 : Int) * (-76214264621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02AtanDown ^ 2) = (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) := pow_two q11EdgeS003G023082P02AtanDown
  have hBridge8 : (q11EdgeS003G023082P02AtanDown ^ 2) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P02AtanDown ^ 2)) = N3.frac (-5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P02AtanH3 = N3.frac (13104552688949139963420155305238636763786908484845) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ce30c4aaeea446f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P02AtanH4 = N3.frac (1204173317143222055573197) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2bb5e23cc1abc49e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-5808614131719812273641 : Int) * (1204173317143222055573197 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-6994578146998042916144027029701487588069200277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH4) = N3.frac (-6994578146998042916144027029701487588069200277) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-6994578146998042916144027029701487588069200277 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13104552688949139963420155305238636763786908484845 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH4)) = N3.frac (13104552688949139963420155305238636763786908484845) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13104552688949139963420155305238636763786908484845 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13104552688949139963420155305238636763786908484845 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH4)) = q11EdgeS003G023082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P02AtanDown ^ 2) 3 2 q11EdgeS003G023082P02AtanH4 q11EdgeS003G023082P02AtanH3 q11EdgeS003G023082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b72b0b12f6f51435 : q11EdgeS003G023082P02AtanH2 = N3.frac (110930768631343728564758243057362342690160796017239518105689182312227692663) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanH2_exact : hsum (-q11EdgeS003G023082P02AtanDown ^ 2) 2 4 = q11EdgeS003G023082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76214264621 : Int) * (-76214264621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02AtanDown ^ 2) = (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) := pow_two q11EdgeS003G023082P02AtanDown
  have hBridge8 : (q11EdgeS003G023082P02AtanDown ^ 2) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P02AtanDown ^ 2)) = N3.frac (-5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P02AtanH2 = N3.frac (110930768631343728564758243057362342690160796017239518105689182312227692663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b72b0b12f6f51435
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P02AtanH3 = N3.frac (13104552688949139963420155305238636763786908484845) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ce30c4aaeea446f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-5808614131719812273641 : Int) * (13104552688949139963420155305238636763786908484845 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-76119289938896839797899897888304761394137897184895251194401673841470645 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH3) = N3.frac (-76119289938896839797899897888304761394137897184895251194401673841470645) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-76119289938896839797899897888304761394137897184895251194401673841470645 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110930768631343728564758243057362342690160796017239518105689182312227692663 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH3)) = N3.frac (110930768631343728564758243057362342690160796017239518105689182312227692663) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110930768631343728564758243057362342690160796017239518105689182312227692663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110930768631343728564758243057362342690160796017239518105689182312227692663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH3)) = q11EdgeS003G023082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P02AtanDown ^ 2) 2 3 q11EdgeS003G023082P02AtanH3 q11EdgeS003G023082P02AtanH2 q11EdgeS003G023082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9ee953cf0f763af9 : q11EdgeS003G023082P02AtanH1 = N3.frac (223634284741380994611432524817586059497306025801964416020977980690500298861618008154546581724344497) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanH1_exact : hsum (-q11EdgeS003G023082P02AtanDown ^ 2) 1 5 = q11EdgeS003G023082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76214264621 : Int) * (-76214264621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02AtanDown ^ 2) = (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) := pow_two q11EdgeS003G023082P02AtanDown
  have hBridge8 : (q11EdgeS003G023082P02AtanDown ^ 2) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P02AtanDown ^ 2)) = N3.frac (-5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P02AtanH1 = N3.frac (223634284741380994611432524817586059497306025801964416020977980690500298861618008154546581724344497) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ee953cf0f763af9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P02AtanH2 = N3.frac (110930768631343728564758243057362342690160796017239518105689182312227692663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b72b0b12f6f51435
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-5808614131719812273641 : Int) * (110930768631343728564758243057362342690160796017239518105689182312227692663 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-644354030314564040044754330216912535977949045484124823461388130832772345349249597864437403995983 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH2) = N3.frac (-644354030314564040044754330216912535977949045484124823461388130832772345349249597864437403995983) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-644354030314564040044754330216912535977949045484124823461388130832772345349249597864437403995983 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223634284741380994611432524817586059497306025801964416020977980690500298861618008154546581724344497 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH2)) = N3.frac (223634284741380994611432524817586059497306025801964416020977980690500298861618008154546581724344497) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223634284741380994611432524817586059497306025801964416020977980690500298861618008154546581724344497 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223634284741380994611432524817586059497306025801964416020977980690500298861618008154546581724344497 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH2)) = q11EdgeS003G023082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P02AtanDown ^ 2) 1 4 q11EdgeS003G023082P02AtanH2 q11EdgeS003G023082P02AtanH1 q11EdgeS003G023082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_36e74090021e577a : q11EdgeS003G023082P02AtanH0 = N3.frac (812109706330690367712895965115730820616331662423032723675252200002525078795244432717394342514263889256820767033709543909863) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanH0_exact : hsum (-q11EdgeS003G023082P02AtanDown ^ 2) 0 6 = q11EdgeS003G023082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76214264621 : Int) * (-76214264621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P02AtanDown ^ 2) = (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) := pow_two q11EdgeS003G023082P02AtanDown
  have hBridge8 : (q11EdgeS003G023082P02AtanDown ^ 2) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P02AtanDown ^ 2)) = N3.frac (-5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P02AtanH0 = N3.frac (812109706330690367712895965115730820616331662423032723675252200002525078795244432717394342514263889256820767033709543909863) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36e74090021e577a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P02AtanH1 = N3.frac (223634284741380994611432524817586059497306025801964416020977980690500298861618008154546581724344497) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ee953cf0f763af9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-5808614131719812273641 : Int) * (223634284741380994611432524817586059497306025801964416020977980690500298861618008154546581724344497 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-1299005266685838028718574065217919797525662318172682866405497307778922140060543590943943768979527645488732137705916503577 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH1) = N3.frac (-1299005266685838028718574065217919797525662318172682866405497307778922140060543590943943768979527645488732137705916503577) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-1299005266685838028718574065217919797525662318172682866405497307778922140060543590943943768979527645488732137705916503577 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812109706330690367712895965115730820616331662423032723675252200002525078795244432717394342514263889256820767033709543909863 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH1)) = N3.frac (812109706330690367712895965115730820616331662423032723675252200002525078795244432717394342514263889256820767033709543909863) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812109706330690367712895965115730820616331662423032723675252200002525078795244432717394342514263889256820767033709543909863 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812109706330690367712895965115730820616331662423032723675252200002525078795244432717394342514263889256820767033709543909863 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P02AtanDown ^ 2)) * q11EdgeS003G023082P02AtanH1)) = q11EdgeS003G023082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P02AtanDown ^ 2) 0 5 q11EdgeS003G023082P02AtanH1 q11EdgeS003G023082P02AtanH0 q11EdgeS003G023082P02AtanH1_exact hBridge33
theorem q11EdgeS003G023082P02AtanP0_exact : (q11EdgeS003G023082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G023082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a86b585286f63375 : q11EdgeS003G023082P02AtanP1 = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanP1_exact : (q11EdgeS003G023082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G023082P02AtanP1 = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a86b585286f63375
  have hBridge2 : q11EdgeS003G023082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76214264621 : Int) * (-76214264621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P02AtanDown ^ 2) = (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) := pow_two q11EdgeS003G023082P02AtanDown
  have hBridge10 : (q11EdgeS003G023082P02AtanDown ^ 2) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5808614131719812273641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P02AtanP0 * (q11EdgeS003G023082P02AtanDown ^ 2)) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5808614131719812273641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5808614131719812273641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P02AtanP0 * (q11EdgeS003G023082P02AtanDown ^ 2)) = q11EdgeS003G023082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P02AtanDown ^ 2) 0 q11EdgeS003G023082P02AtanP0 q11EdgeS003G023082P02AtanP1 q11EdgeS003G023082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_719bdef4f64ce647 : q11EdgeS003G023082P02AtanP2 = N3.frac (33739998131215108650194832551226225863396881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanP2_exact : (q11EdgeS003G023082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G023082P02AtanP2 = N3.frac (33739998131215108650194832551226225863396881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_719bdef4f64ce647
  have hBridge2 : q11EdgeS003G023082P02AtanP1 = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a86b585286f63375
  have hBridge3 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76214264621 : Int) * (-76214264621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P02AtanDown ^ 2) = (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) := pow_two q11EdgeS003G023082P02AtanDown
  have hBridge10 : (q11EdgeS003G023082P02AtanDown ^ 2) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5808614131719812273641 : Int) * (5808614131719812273641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33739998131215108650194832551226225863396881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P02AtanP1 * (q11EdgeS003G023082P02AtanDown ^ 2)) = N3.frac (33739998131215108650194832551226225863396881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33739998131215108650194832551226225863396881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33739998131215108650194832551226225863396881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P02AtanP1 * (q11EdgeS003G023082P02AtanDown ^ 2)) = q11EdgeS003G023082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P02AtanDown ^ 2) 1 q11EdgeS003G023082P02AtanP1 q11EdgeS003G023082P02AtanP2 q11EdgeS003G023082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5eec8a6b033896fd : q11EdgeS003G023082P02AtanP3 = N3.frac (195982629949176137073695078671779025884252224879204518192157913721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanP3_exact : (q11EdgeS003G023082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G023082P02AtanP3 = N3.frac (195982629949176137073695078671779025884252224879204518192157913721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5eec8a6b033896fd
  have hBridge2 : q11EdgeS003G023082P02AtanP2 = N3.frac (33739998131215108650194832551226225863396881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_719bdef4f64ce647
  have hBridge3 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76214264621 : Int) * (-76214264621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P02AtanDown ^ 2) = (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) := pow_two q11EdgeS003G023082P02AtanDown
  have hBridge10 : (q11EdgeS003G023082P02AtanDown ^ 2) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33739998131215108650194832551226225863396881 : Int) * (5808614131719812273641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (195982629949176137073695078671779025884252224879204518192157913721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P02AtanP2 * (q11EdgeS003G023082P02AtanDown ^ 2)) = N3.frac (195982629949176137073695078671779025884252224879204518192157913721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195982629949176137073695078671779025884252224879204518192157913721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (195982629949176137073695078671779025884252224879204518192157913721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P02AtanP2 * (q11EdgeS003G023082P02AtanDown ^ 2)) = q11EdgeS003G023082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P02AtanDown ^ 2) 2 q11EdgeS003G023082P02AtanP2 q11EdgeS003G023082P02AtanP3 q11EdgeS003G023082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2ef989b2038ce74b : q11EdgeS003G023082P02AtanP4 = N3.frac (1138387473894399024072117437859850287612567870805616916897428061842616526262624120528161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanP4_exact : (q11EdgeS003G023082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G023082P02AtanP4 = N3.frac (1138387473894399024072117437859850287612567870805616916897428061842616526262624120528161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ef989b2038ce74b
  have hBridge2 : q11EdgeS003G023082P02AtanP3 = N3.frac (195982629949176137073695078671779025884252224879204518192157913721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5eec8a6b033896fd
  have hBridge3 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76214264621 : Int) * (-76214264621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P02AtanDown ^ 2) = (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) := pow_two q11EdgeS003G023082P02AtanDown
  have hBridge10 : (q11EdgeS003G023082P02AtanDown ^ 2) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (195982629949176137073695078671779025884252224879204518192157913721 : Int) * (5808614131719812273641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1138387473894399024072117437859850287612567870805616916897428061842616526262624120528161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P02AtanP3 * (q11EdgeS003G023082P02AtanDown ^ 2)) = N3.frac (1138387473894399024072117437859850287612567870805616916897428061842616526262624120528161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1138387473894399024072117437859850287612567870805616916897428061842616526262624120528161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1138387473894399024072117437859850287612567870805616916897428061842616526262624120528161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P02AtanP3 * (q11EdgeS003G023082P02AtanDown ^ 2)) = q11EdgeS003G023082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P02AtanDown ^ 2) 3 q11EdgeS003G023082P02AtanP3 q11EdgeS003G023082P02AtanP4 q11EdgeS003G023082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1d46ef66d6c94b00 : q11EdgeS003G023082P02AtanP5 = N3.frac (6612453568235825048846272406896883121469838356192359034474070776880554497243380841318904024519434591178504201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanP5_exact : (q11EdgeS003G023082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G023082P02AtanP5 = N3.frac (6612453568235825048846272406896883121469838356192359034474070776880554497243380841318904024519434591178504201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d46ef66d6c94b00
  have hBridge2 : q11EdgeS003G023082P02AtanP4 = N3.frac (1138387473894399024072117437859850287612567870805616916897428061842616526262624120528161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ef989b2038ce74b
  have hBridge3 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76214264621 : Int) * (-76214264621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P02AtanDown ^ 2) = (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) := pow_two q11EdgeS003G023082P02AtanDown
  have hBridge10 : (q11EdgeS003G023082P02AtanDown ^ 2) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1138387473894399024072117437859850287612567870805616916897428061842616526262624120528161 : Int) * (5808614131719812273641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6612453568235825048846272406896883121469838356192359034474070776880554497243380841318904024519434591178504201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P02AtanP4 * (q11EdgeS003G023082P02AtanDown ^ 2)) = N3.frac (6612453568235825048846272406896883121469838356192359034474070776880554497243380841318904024519434591178504201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6612453568235825048846272406896883121469838356192359034474070776880554497243380841318904024519434591178504201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6612453568235825048846272406896883121469838356192359034474070776880554497243380841318904024519434591178504201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P02AtanP4 * (q11EdgeS003G023082P02AtanDown ^ 2)) = q11EdgeS003G023082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P02AtanDown ^ 2) 4 q11EdgeS003G023082P02AtanP4 q11EdgeS003G023082P02AtanP5 q11EdgeS003G023082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0f806cbfa0c863dc : q11EdgeS003G023082P02AtanP6 = N3.frac (38409191241795711356469595715056152384321179495166189570847175635838705338370649651241220224583777993493266870839446761607280065841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanP6_exact : (q11EdgeS003G023082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G023082P02AtanP6 = N3.frac (38409191241795711356469595715056152384321179495166189570847175635838705338370649651241220224583777993493266870839446761607280065841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0f806cbfa0c863dc
  have hBridge2 : q11EdgeS003G023082P02AtanP5 = N3.frac (6612453568235825048846272406896883121469838356192359034474070776880554497243380841318904024519434591178504201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d46ef66d6c94b00
  have hBridge3 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76214264621 : Int) * (-76214264621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5808614131719812273641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P02AtanDown ^ 2) = (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanDown) := pow_two q11EdgeS003G023082P02AtanDown
  have hBridge10 : (q11EdgeS003G023082P02AtanDown ^ 2) = N3.frac (5808614131719812273641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6612453568235825048846272406896883121469838356192359034474070776880554497243380841318904024519434591178504201 : Int) * (5808614131719812273641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (38409191241795711356469595715056152384321179495166189570847175635838705338370649651241220224583777993493266870839446761607280065841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P02AtanP5 * (q11EdgeS003G023082P02AtanDown ^ 2)) = N3.frac (38409191241795711356469595715056152384321179495166189570847175635838705338370649651241220224583777993493266870839446761607280065841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38409191241795711356469595715056152384321179495166189570847175635838705338370649651241220224583777993493266870839446761607280065841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (38409191241795711356469595715056152384321179495166189570847175635838705338370649651241220224583777993493266870839446761607280065841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P02AtanP5 * (q11EdgeS003G023082P02AtanDown ^ 2)) = q11EdgeS003G023082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P02AtanDown ^ 2) 5 q11EdgeS003G023082P02AtanP5 q11EdgeS003G023082P02AtanP6 q11EdgeS003G023082P02AtanP5_exact hBridge19
def q11EdgeS003G023082P02AtanSeries : QI := ⟨((-972733718082430039366506877493667639429286688366196164280879023587619604398380362033292775050152433690645209262113252971662038377070088974642450483468916981039 : Rat) / (4095 * 2 ^ 520)), ((-972733718069644634836155825393377455480847926392449288451352702080699092026559696789563277281356155589377051040197246280997668420272176055625647574645204615889 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G023082P02AtanShifted : QI := ⟨((235615378764651951414351113999671648838354720897824818419141128741132310514360317977142516515282958005390434846748291659363668682226380206186678953841295248103148215069687809 : Rat) / (390529632568359375 * 2 ^ 520)), ((235615378765871262609578012051746560979323963541751933006376070134126938278422340482816334827432928978854450802713778480852659308747111849165234389945359428626304442739605503 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G023082P02AtanPositive : QI := ⟨((1869963982912355731024328226845107844196079019542968663165240505017929166647459627936147842236193193883570715197091048283713633005773987733298744880837817311690506442000941057 : Rat) / (390529632568359375 * 2 ^ 520)), ((1869963982913575042226257392166850106815900268091150287016639021000196969567988689517998494496481736008158226667093823866969064118045898621668672649719581834490352829910106111 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G023082P02AtanValue : QI := ⟨((191730561093 : Rat) / 137438953472), ((766922244373 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5b530ba7f184c15c : q11EdgeS003G023082P02AtanSeries.lo = N3.frac (-972733718082430039366506877493667639429286688366196164280879023587619604398380362033292775050152433690645209262113252971662038377070088974642450483468916981039) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7008fefe8dd26ee7 : q11EdgeS003G023082P02AtanSeries.hi = N3.frac (-972733718069644634836155825393377455480847926392449288451352702080699092026559696789563277281356155589377051040197246280997668420272176055625647574645204615889) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanSeries_exact : atser q11EdgeS003G023082P02AtanRatio = q11EdgeS003G023082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082P02AtanRatio q11EdgeS003G023082P02AtanDown q11EdgeS003G023082P02AtanUp q11EdgeS003G023082P02AtanH0 q11EdgeS003G023082P02AtanP6 q11EdgeS003G023082P02AtanSeries
    q11EdgeS003G023082P02AtanDown_exact q11EdgeS003G023082P02AtanUp_exact q11EdgeS003G023082P02AtanH0_exact q11EdgeS003G023082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P02AtanDown = N3.frac (-76214264621) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082P02AtanUp = N3.frac (-19053566155) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G023082P02AtanH0 = N3.frac (812109706330690367712895965115730820616331662423032723675252200002525078795244432717394342514263889256820767033709543909863) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36e74090021e577a
  have hBridge7 : q11EdgeS003G023082P02AtanP6 = N3.frac (38409191241795711356469595715056152384321179495166189570847175635838705338370649651241220224583777993493266870839446761607280065841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0f806cbfa0c863dc
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-76214264621 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76214264620 rfl
  have hBridge11 : q11EdgeS003G023082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-76214264621 : Int) * (812109706330690367712895965115730820616331662423032723675252200002525078795244432717394342514263889256820767033709543909863 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-61894344059569834618486447639573493652258583634209858047528042839904863223489635071500522529990418522843976967875332406799517653856923 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanH0) = N3.frac (-61894344059569834618486447639573493652258583634209858047528042839904863223489635071500522529990418522843976967875332406799517653856923) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G023082P02AtanDown) = N3.frac (76214264621) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-76214264621) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (76214264621 : Int) * (38409191241795711356469595715056152384321179495166189570847175635838705338370649651241220224583777993493266870839446761607280065841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2927328265180813940544908628168177311692754465499435162324797071060275019932626037499379719299365105580012257475930223894378746218064276911261 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G023082P02AtanDown) * q11EdgeS003G023082P02AtanP6) = N3.frac (2927328265180813940544908628168177311692754465499435162324797071060275019932626037499379719299365105580012257475930223894378746218064276911261) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2927328265180813940544908628168177311692754465499435162324797071060275019932626037499379719299365105580012257475930223894378746218064276911261 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2927328265180813940544908628168177311692754465499435162324797071060275019932626037499379719299365105580012257475930223894378746218064276911261 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G023082P02AtanDown) * q11EdgeS003G023082P02AtanP6) / (13 : Rat)) = N3.frac (2927328265180813940544908628168177311692754465499435162324797071060275019932626037499379719299365105580012257475930223894378746218064276911261) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-61894344059569834618486447639573493652258583634209858047528042839904863223489635071500522529990418522843976967875332406799517653856923 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2927328265180813940544908628168177311692754465499435162324797071060275019932626037499379719299365105580012257475930223894378746218064276911261 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-972733718082430039366506877493667639429286688366196164280879023587619604398380362033292775050152433690645209262113252971662038377070088974642450483468916981039 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanH0) - (((-q11EdgeS003G023082P02AtanDown) * q11EdgeS003G023082P02AtanP6) / (13 : Rat))) = N3.frac (-972733718082430039366506877493667639429286688366196164280879023587619604398380362033292775050152433690645209262113252971662038377070088974642450483468916981039) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-61894344059569834618486447639573493652258583634209858047528042839904863223489635071500522529990418522843976967875332406799517653856923 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2927328265180813940544908628168177311692754465499435162324797071060275019932626037499379719299365105580012257475930223894378746218064276911261 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-972733718082428195149699813580885096136850942414489797845565758943467339776225594060030217495748809081422050662096737563939828541029035516032333102974462886609 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanH0) + (((-q11EdgeS003G023082P02AtanDown) * q11EdgeS003G023082P02AtanP6) / (13 : Rat))) = N3.frac (-972733718082428195149699813580885096136850942414489797845565758943467339776225594060030217495748809081422050662096737563939828541029035516032333102974462886609) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-19053566155 : Int) * 1099511627776 - (-76214264621 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G023082P02AtanUp - q11EdgeS003G023082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-972733718082428195149699813580885096136850942414489797845565758943467339776225594060030217495748809081422050662096737563939828541029035516032333102974462886609 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-972733718069644634836155825393377455480847926392449288451352702080699092026559696789563277281356155589377051040197246280997668420272176055625647574645204615889 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanH0) + (((-q11EdgeS003G023082P02AtanDown) * q11EdgeS003G023082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P02AtanUp - q11EdgeS003G023082P02AtanDown)) = N3.frac (-972733718069644634836155825393377455480847926392449288451352702080699092026559696789563277281356155589377051040197246280997668420272176055625647574645204615889) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G023082P02AtanSeries.lo = N3.frac (-972733718082430039366506877493667639429286688366196164280879023587619604398380362033292775050152433690645209262113252971662038377070088974642450483468916981039) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b530ba7f184c15c
  have hBridge53 : q11EdgeS003G023082P02AtanSeries.hi = N3.frac (-972733718069644634836155825393377455480847926392449288451352702080699092026559696789563277281356155589377051040197246280997668420272176055625647574645204615889) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7008fefe8dd26ee7
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-972733718082430039366506877493667639429286688366196164280879023587619604398380362033292775050152433690645209262113252971662038377070088974642450483468916981039 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-972733718082430039366506877493667639429286688366196164280879023587619604398380362033292775050152433690645209262113252971662038377070088974642450483468916981039 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanH0) - (((-q11EdgeS003G023082P02AtanDown) * q11EdgeS003G023082P02AtanP6) / (13 : Rat))) = q11EdgeS003G023082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-972733718069644634836155825393377455480847926392449288451352702080699092026559696789563277281356155589377051040197246280997668420272176055625647574645204615889 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-972733718069644634836155825393377455480847926392449288451352702080699092026559696789563277281356155589377051040197246280997668420272176055625647574645204615889 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G023082P02AtanDown * q11EdgeS003G023082P02AtanH0) + (((-q11EdgeS003G023082P02AtanDown) * q11EdgeS003G023082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P02AtanUp - q11EdgeS003G023082P02AtanDown)) = q11EdgeS003G023082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_279095dc74302daf : q11EdgeS003G023082P02AtanShifted.lo = N3.frac (235615378764651951414351113999671648838354720897824818419141128741132310514360317977142516515282958005390434846748291659363668682226380206186678953841295248103148215069687809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99d20fba4485d5f4 : q11EdgeS003G023082P02AtanShifted.hi = N3.frac (235615378765871262609578012051746560979323963541751933006376070134126938278422340482816334827432928978854450802713778480852659308747111849165234389945359428626304442739605503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanShifted_exact : atanS q11EdgeS003G023082P02AtanReduced = q11EdgeS003G023082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082P02AtanReduced q11EdgeS003G023082P02AtanRatio q11EdgeS003G023082P02AtanIndex q11EdgeS003G023082P02AtanSeries q11EdgeS003G023082P02AtanShifted
    q11EdgeS003G023082P02AtanIndex_exact q11EdgeS003G023082P02AtanRatio_exact q11EdgeS003G023082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G023082P02AtanSeries.lo = N3.frac (-972733718082430039366506877493667639429286688366196164280879023587619604398380362033292775050152433690645209262113252971662038377070088974642450483468916981039) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b530ba7f184c15c
  have hBridge9 : q11EdgeS003G023082P02AtanSeries.hi = N3.frac (-972733718069644634836155825393377455480847926392449288451352702080699092026559696789563277281356155589377051040197246280997668420272176055625647574645204615889) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7008fefe8dd26ee7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-972733718082430039366506877493667639429286688366196164280879023587619604398380362033292775050152433690645209262113252971662038377070088974642450483468916981039 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (235615378764651951414351113999671648838354720897824818419141128741132310514360317977142516515282958005390434846748291659363668682226380206186678953841295248103148215069687809 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G023082P02AtanSeries.lo) = N3.frac (235615378764651951414351113999671648838354720897824818419141128741132310514360317977142516515282958005390434846748291659363668682226380206186678953841295248103148215069687809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-972733718069644634836155825393377455480847926392449288451352702080699092026559696789563277281356155589377051040197246280997668420272176055625647574645204615889 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (235615378765871262609578012051746560979323963541751933006376070134126938278422340482816334827432928978854450802713778480852659308747111849165234389945359428626304442739605503 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G023082P02AtanSeries.hi) = N3.frac (235615378765871262609578012051746560979323963541751933006376070134126938278422340482816334827432928978854450802713778480852659308747111849165234389945359428626304442739605503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G023082P02AtanShifted.lo = N3.frac (235615378764651951414351113999671648838354720897824818419141128741132310514360317977142516515282958005390434846748291659363668682226380206186678953841295248103148215069687809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_279095dc74302daf
  have hBridge21 : q11EdgeS003G023082P02AtanShifted.hi = N3.frac (235615378765871262609578012051746560979323963541751933006376070134126938278422340482816334827432928978854450802713778480852659308747111849165234389945359428626304442739605503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99d20fba4485d5f4
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (235615378764651951414351113999671648838354720897824818419141128741132310514360317977142516515282958005390434846748291659363668682226380206186678953841295248103148215069687809 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (235615378764651951414351113999671648838354720897824818419141128741132310514360317977142516515282958005390434846748291659363668682226380206186678953841295248103148215069687809 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G023082P02AtanSeries.lo) = q11EdgeS003G023082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (235615378765871262609578012051746560979323963541751933006376070134126938278422340482816334827432928978854450802713778480852659308747111849165234389945359428626304442739605503 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (235615378765871262609578012051746560979323963541751933006376070134126938278422340482816334827432928978854450802713778480852659308747111849165234389945359428626304442739605503 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G023082P02AtanSeries.hi) = q11EdgeS003G023082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G023082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d703e87428088321 : q11EdgeS003G023082P02AtanPositive.lo = N3.frac (1869963982912355731024328226845107844196079019542968663165240505017929166647459627936147842236193193883570715197091048283713633005773987733298744880837817311690506442000941057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab9d5c1cb5977e8b : q11EdgeS003G023082P02AtanPositive.hi = N3.frac (1869963982913575042226257392166850106815900268091150287016639021000196969567988689517998494496481736008158226667093823866969064118045898621668672649719581834490352829910106111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P02AtanPositive_exact : atanP q11EdgeS003G023082P02AtanMagnitude = q11EdgeS003G023082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082P02AtanMagnitude q11EdgeS003G023082P02AtanReduced q11EdgeS003G023082P02AtanShifted q11EdgeS003G023082P02AtanPositive
    q11EdgeS003G023082P02AtanReduced_exact q11EdgeS003G023082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P02AtanMagnitude = N3.frac (9461970129065078841869) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (1 : Int) * 1680500573050000000000 < (9461970129065078841869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7781469556015078841868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082P02AtanShifted.lo = N3.frac (235615378764651951414351113999671648838354720897824818419141128741132310514360317977142516515282958005390434846748291659363668682226380206186678953841295248103148215069687809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_279095dc74302daf
  have hBridge24 : q11EdgeS003G023082P02AtanShifted.hi = N3.frac (235615378765871262609578012051746560979323963541751933006376070134126938278422340482816334827432928978854450802713778480852659308747111849165234389945359428626304442739605503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99d20fba4485d5f4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (235615378765871262609578012051746560979323963541751933006376070134126938278422340482816334827432928978854450802713778480852659308747111849165234389945359428626304442739605503 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1869963982912355731024328226845107844196079019542968663165240505017929166647459627936147842236193193883570715197091048283713633005773987733298744880837817311690506442000941057 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P02AtanShifted.hi) = N3.frac (1869963982912355731024328226845107844196079019542968663165240505017929166647459627936147842236193193883570715197091048283713633005773987733298744880837817311690506442000941057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (235615378764651951414351113999671648838354720897824818419141128741132310514360317977142516515282958005390434846748291659363668682226380206186678953841295248103148215069687809 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1869963982913575042226257392166850106815900268091150287016639021000196969567988689517998494496481736008158226667093823866969064118045898621668672649719581834490352829910106111 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P02AtanShifted.lo) = N3.frac (1869963982913575042226257392166850106815900268091150287016639021000196969567988689517998494496481736008158226667093823866969064118045898621668672649719581834490352829910106111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082P02AtanPositive.lo = N3.frac (1869963982912355731024328226845107844196079019542968663165240505017929166647459627936147842236193193883570715197091048283713633005773987733298744880837817311690506442000941057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d703e87428088321
  have hBridge46 : q11EdgeS003G023082P02AtanPositive.hi = N3.frac (1869963982913575042226257392166850106815900268091150287016639021000196969567988689517998494496481736008158226667093823866969064118045898621668672649719581834490352829910106111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab9d5c1cb5977e8b
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1869963982912355731024328226845107844196079019542968663165240505017929166647459627936147842236193193883570715197091048283713633005773987733298744880837817311690506442000941057 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1869963982912355731024328226845107844196079019542968663165240505017929166647459627936147842236193193883570715197091048283713633005773987733298744880837817311690506442000941057 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P02AtanShifted.hi) = q11EdgeS003G023082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1869963982913575042226257392166850106815900268091150287016639021000196969567988689517998494496481736008158226667093823866969064118045898621668672649719581834490352829910106111 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1869963982913575042226257392166850106815900268091150287016639021000196969567988689517998494496481736008158226667093823866969064118045898621668672649719581834490352829910106111 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P02AtanShifted.lo) = q11EdgeS003G023082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082P02AtanValue_exact : atanI q11EdgeS003G023082P02AtanArgument = q11EdgeS003G023082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082P02AtanArgument q11EdgeS003G023082P02AtanMagnitude q11EdgeS003G023082P02AtanPositive q11EdgeS003G023082P02AtanValue
    q11EdgeS003G023082P02AtanMagnitude_exact q11EdgeS003G023082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P02AtanArgument = N3.frac (9461970129065078841869) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (0 : Int) * 1680500573050000000000 ≤ (9461970129065078841869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9461970129065078841869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P02AtanPositive.lo = N3.frac (1869963982912355731024328226845107844196079019542968663165240505017929166647459627936147842236193193883570715197091048283713633005773987733298744880837817311690506442000941057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d703e87428088321
  have hBridge10 : q11EdgeS003G023082P02AtanPositive.hi = N3.frac (1869963982913575042226257392166850106815900268091150287016639021000196969567988689517998494496481736008158226667093823866969064118045898621668672649719581834490352829910106111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab9d5c1cb5977e8b
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1533844488744 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1869963982912355731024328226845107844196079019542968663165240505017929166647459627936147842236193193883570715197091048283713633005773987733298744880837817311690506442000941057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 744104124557836505342871444779095560166963527222688717606406621377568694980129821166291239828659848813969870017544904829553878713233977894974938525397924370268836105899999232 rfl
  have hInt13 : (1869963982912355731024328226845107844196079019542968663165240505017929166647459627936147842236193193883570715197091048283713633005773987733298744880837817311690506442000941057 : Int) * 1099511627776 < ((1533844488744 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 596349329375633590427529736071806292665751390631946313687001193857798094647584409058407862978797903539318227132690944248720587842306090560363093522451547629731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS003G023082P02AtanPositive.lo) = N3.frac (1533844488744) 1099511627776 := root129_rdn_cert (1533844488744 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1533844488746 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1869963982913575042226257392166850106815900268091150287016639021000196969567988689517998494496481736008158226667093823866969064118045898621668672649719581834490352829910106111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 744297515023014003930316201381132940698102615110182328047022347248277172326771716178780731868362225404504149650515927198002362551331417850369736224335419383028829858494939135 rfl
  have hInt17 : (1869963982913575042226257392166850106815900268091150287016639021000196969567988689517998494496481736008158226667093823866969064118045898621668672649719581834490352829910106111 : Int) * 1099511627776 ≤ (1533844488746 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 596155938910456091840084979469768912134612302744452703246385467987089617300942514045918370939095526948783947499719921880272104004208650604968295823514052616971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS003G023082P02AtanPositive.hi) = N3.frac (1533844488746) 1099511627776 := root129_rup_cert (1533844488746 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082P02AtanValue.lo = N3.frac (191730561093) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G023082P02AtanValue.hi = N3.frac (766922244373) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1533844488744 : Int) * 137438953472 = (191730561093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082P02AtanPositive.lo) = q11EdgeS003G023082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1533844488746 : Int) * 549755813888 = (766922244373 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082P02AtanPositive.hi) = q11EdgeS003G023082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082P02 : EV := ⟨⟨((-244780774131 : Rat) / 1099511627776), ((-122390387063 : Rat) / 549755813888)⟩, ⟨((21717370737 : Rat) / 34359738368), ((1389911727171 : Rat) / 2199023255552)⟩, ⟨((191730561093 : Rat) / 137438953472), ((766922244373 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G023082P02AtU_exact : edge q11EdgeS003G023082P02U q11EdgeS003G023082Y = q11EdgeS003G023082P02 := by
  refine q11Edge082_exact q11EdgeS003G023082P02U q11EdgeS003G023082Y q11EdgeS003G023082P02LogArgument q11EdgeS003G023082P02AtanArgument q11EdgeS003G023082P02LogValue q11EdgeS003G023082P02AtanValue q11EdgeS003G023082P02
    q11EdgeS003G023082P02LogArgument_exact q11EdgeS003G023082P02AtanArgument_exact q11EdgeS003G023082P02LogValue_exact q11EdgeS003G023082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P02U = N3.frac (9461970129065078841869) (5107705122938974405000) := rfl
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
  have hInt18 : (0 : Int) * 5107705122938974405000 ≤ (9461970129065078841869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9461970129065078841869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082P02LogValue.lo = N3.frac (21717370737) (17179869184) := rfl
  have hBridge25 : q11EdgeS003G023082P02LogValue.hi = N3.frac (1389911727171) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (21717370737 : Int) * (34359738368 : Int) = (21717370737 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.lo) = N3.frac (21717370737) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1389911727171 : Int) * (2199023255552 : Int) = (1389911727171 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.hi) = N3.frac (1389911727171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082P02AtanValue.lo = N3.frac (191730561093) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G023082P02AtanValue.hi = N3.frac (766922244373) (549755813888) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((21717370737 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-12642367631 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.lo) - (1 : Rat)) = N3.frac (-12642367631) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (175499411685076435786048471040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9461970129065078841869 : Int) * (-12642367631 : Int) * (175499411685076435786048471040000 : Int) = (-119621704885181245042907613142339 : Int) * 5107705122938974405000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS003G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.lo) - (1 : Rat))) = N3.frac (-119621704885181245042907613142339) (175499411685076435786048471040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1096871323031727723662802944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (191730561093 : Int) * (1096871323031727723662802944 : Int) = (503442684043725834911953125 : Int) * 1021541024587794881 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082P02AtanValue.lo) = N3.frac (503442684043725834911953125) (1096871323031727723662802944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (175499411685076435786048471040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1096871323031727723662802944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (175499411685076435786048471040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-119621704885181245042907613142339 : Int) * 1096871323031727723662802944 + (503442684043725834911953125 : Int) * 175499411685076435786048471040000) * (175499411685076435786048471040000 : Int) = (-39070875438185111456995113142339 : Int) * 175499411685076435786048471040000 * 1096871323031727723662802944 := rfl
  have hBridge57 : ((q11EdgeS003G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P02AtanValue.lo)) = N3.frac (-39070875438185111456995113142339) (175499411685076435786048471040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1389911727171 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-809111528381 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.hi) - (1 : Rat)) = N3.frac (-809111528381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9461970129065078841869 : Int) * (-809111528381 : Int) * (11231962347844891890307102146560000 : Int) = (-7655789112623213772358892004584089 : Int) * 5107705122938974405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7655789112623213772358892004584089) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (766922244373 : Int) * (4387485292126910894651211776 : Int) = (2013770736177529121793203125 : Int) * 1021541024587794881 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082P02AtanValue.hi) = N3.frac (2013770736177529121793203125) (4387485292126910894651211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7655789112623213772358892004584089 : Int) * 4387485292126910894651211776 + (2013770736177529121793203125 : Int) * 11231962347844891890307102146560000) * (11231962347844891890307102146560000 : Int) = (-2500536028008739220568292004584089 : Int) * 11231962347844891890307102146560000 * 4387485292126910894651211776 := rfl
  have hBridge77 : ((q11EdgeS003G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P02AtanValue.hi)) = N3.frac (-2500536028008739220568292004584089) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (175499411685076435786048471040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-244780774131 : Int) * 175499411685076435786048471040000 ≤ (-39070875438185111456995113142339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135827966326572357849690392231936 rfl
  have hInt80 : (-39070875438185111456995113142339 : Int) * 1099511627776 < ((-244780774131 : Int)+1) * 175499411685076435786048471040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39671445358504077936358078808063 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P02AtanValue.lo))) = N3.frac (-244780774131) 1099511627776 := root129_rdn_cert (-244780774131 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11231962347844891890307102146560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-244780774126 : Int)-1) * 11231962347844891890307102146560000 < (-2500536028008739220568292004584089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2366698671460589468682459793063935 rfl
  have hInt84 : (-2500536028008739220568292004584089 : Int) * 1099511627776 ≤ (-244780774126 : Int) * 11231962347844891890307102146560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8865263676384302421624642353496064 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P02AtanValue.hi))) = N3.frac (-244780774126) 1099511627776 := root129_rup_cert (-244780774126 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082P02.g.lo = N3.frac (-244780774131) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-244780774131 : Int) * 1099511627776 = (-244780774131 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P02AtanValue.lo))) = q11EdgeS003G023082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082P02.g.hi = N3.frac (-122390387063) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-244780774126 : Int) * 549755813888 = (-122390387063 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P02AtanValue.hi))) = q11EdgeS003G023082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082P02.l.lo = N3.frac (21717370737) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (21717370737 : Int) * 34359738368 = (21717370737 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.lo) = q11EdgeS003G023082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082P02.l.hi = N3.frac (1389911727171) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1389911727171 : Int) * 2199023255552 = (1389911727171 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P02LogValue.hi) = q11EdgeS003G023082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082P02.a.lo = N3.frac (191730561093) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (191730561093 : Int) * 137438953472 = (191730561093 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G023082P02AtanValue.lo = q11EdgeS003G023082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082P02.a.hi = N3.frac (766922244373) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (766922244373 : Int) * 549755813888 = (766922244373 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G023082P02AtanValue.hi = q11EdgeS003G023082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082P02_exact : edge (q11EdgeS003G023082X - pinnedEdge 2) q11EdgeS003G023082Y = q11EdgeS003G023082P02 := by
  rw [q11EdgeS003G023082P02U_exact]
  exact q11EdgeS003G023082P02AtU_exact

end Li2Lean.P0.Q11Data
end
