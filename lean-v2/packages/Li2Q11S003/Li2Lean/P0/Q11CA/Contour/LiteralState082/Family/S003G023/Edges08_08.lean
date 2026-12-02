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
def q11EdgeS003G023082P08U : Rat := ((5631191286860848038119 : Rat) / 5107705122938974405000)
def q11EdgeS003G023082P08LogArgument : Rat := ((34534397485238912124695376606801331277058161 : Rat) / 26088651622897043640572477753245104025000000)
def q11EdgeS003G023082P08AtanArgument : Rat := ((5631191286860848038119 : Rat) / 1680500573050000000000)
theorem q11EdgeS003G023082P08U_exact : q11EdgeS003G023082X - pinnedEdge 8 = q11EdgeS003G023082P08U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 32 - (40 : Int) * 5107705122938974405000) * (5107705122938974405000 : Int) = (5631191286860848038119 : Int) * 5107705122938974405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G023082X - pinnedEdge 8) = N3.frac (5631191286860848038119) (5107705122938974405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082P08U = N3.frac (5631191286860848038119) (5107705122938974405000) := rfl
  have hInt9 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5631191286860848038119 : Int) * 5107705122938974405000 = (5631191286860848038119 : Int) * 5107705122938974405000 := rfl
  have hBridge12 : (q11EdgeS003G023082X - pinnedEdge 8) = q11EdgeS003G023082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082P08LogArgument_exact : q11EdgeS003G023082P08U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082P08LogArgument := by
  have hBridge1 : q11EdgeS003G023082P08U = N3.frac (5631191286860848038119) (5107705122938974405000) := rfl
  have hInt2 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5631191286860848038119 : Int) * (5631191286860848038119 : Int) * (26088651622897043640572477753245104025000000 : Int) = (31710315309217533738392876606801331277058161 : Int) * 5107705122938974405000 * 5107705122938974405000 := rfl
  have hBridge6 : (q11EdgeS003G023082P08U * q11EdgeS003G023082P08U) = N3.frac (31710315309217533738392876606801331277058161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08U ^ 2) = (q11EdgeS003G023082P08U * q11EdgeS003G023082P08U) := pow_two q11EdgeS003G023082P08U
  have hBridge8 : (q11EdgeS003G023082P08U ^ 2) = N3.frac (31710315309217533738392876606801331277058161) (26088651622897043640572477753245104025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((31710315309217533738392876606801331277058161 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 26088651622897043640572477753245104025000000) * (26088651622897043640572477753245104025000000 : Int) = (34534397485238912124695376606801331277058161 : Int) * 26088651622897043640572477753245104025000000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082P08U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (34534397485238912124695376606801331277058161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082P08LogArgument = N3.frac (34534397485238912124695376606801331277058161) (26088651622897043640572477753245104025000000) := rfl
  have hInt23 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34534397485238912124695376606801331277058161 : Int) * 26088651622897043640572477753245104025000000 = (34534397485238912124695376606801331277058161 : Int) * 26088651622897043640572477753245104025000000 := rfl
  have hBridge26 : ((q11EdgeS003G023082P08U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082P08AtanArgument_exact : q11EdgeS003G023082P08U / q11EdgeS003G023082Y = q11EdgeS003G023082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G023082P08U = N3.frac (5631191286860848038119) (5107705122938974405000) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5631191286860848038119 : Int) * 1021541024587794881 * (1680500573050000000000 : Int) = (5631191286860848038119 : Int) * 5107705122938974405000 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082P08U / q11EdgeS003G023082Y) = N3.frac (5631191286860848038119) (1680500573050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082P08AtanArgument = N3.frac (5631191286860848038119) (1680500573050000000000) := rfl
  have hInt10 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5631191286860848038119 : Int) * 1680500573050000000000 = (5631191286860848038119 : Int) * 1680500573050000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082P08U / q11EdgeS003G023082Y) = q11EdgeS003G023082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082P08LogK : Int := 0
def q11EdgeS003G023082P08LogDown : Rat := ((5685388035 : Rat) / 4294967296)
def q11EdgeS003G023082P08LogUp : Rat := ((1455459336961 : Rat) / 1099511627776)
def q11EdgeS003G023082P08LogY : Rat := ((1390420739 : Rat) / 9980355331)
theorem q11EdgeS003G023082P08LogK_exact : logRed q11EdgeS003G023082P08LogArgument = q11EdgeS003G023082P08LogK := by
  have hBridge1 : q11EdgeS003G023082P08LogArgument = N3.frac (34534397485238912124695376606801331277058161) (26088651622897043640572477753245104025000000) := rfl
  have hInt2 : (26088651622897043640572477753245104025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (105222385670562515214887125948884817791441 : Int) * 34534397485238912124695376606801331277058161 + (-139286297491245911517616501750665127372469 : Int) * 26088651622897043640572477753245104025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082P08LogArgument.num = (34534397485238912124695376606801331277058161 : Int) ∧ q11EdgeS003G023082P08LogArgument.den = (26088651622897043640572477753245104025000000 : Nat) := N3.canonical hInt2 (105222385670562515214887125948884817791441) (-139286297491245911517616501750665127372469) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 34534397485238912124695376606801331277058161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (34534397485238912124695376606801331277058161 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 34534397485238912124695376606801331277058161 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26088651622897043640572477753245104025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26088651622897043640572477753245104025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26088651622897043640572477753245104025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34534397485238912124695376606801331277058161 : Int) * 1 * (26088651622897043640572477753245104025000000 : Int) = (34534397485238912124695376606801331277058161 : Int) * 26088651622897043640572477753245104025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082P08LogArgument / pow2z (0 : Int)) = N3.frac (34534397485238912124695376606801331277058161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (34534397485238912124695376606801331277058161 : Int) * 3 ≤ (4 : Int) * 26088651622897043640572477753245104025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751414035871438188203781192576422268825517 rfl
  have hBridge42 : (q11EdgeS003G023082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt45 : (2 : Int) * 26088651622897043640572477753245104025000000 ≤ (34534397485238912124695376606801331277058161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51425889209922649092941174313913785781174483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G023082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G023082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 34534397485238912124695376606801331277058161 : Int) - (Nat.log2 26088651622897043640572477753245104025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G023082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G023082P08LogDown_exact : rdn (q11EdgeS003G023082P08LogArgument / pow2z q11EdgeS003G023082P08LogK) = q11EdgeS003G023082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G023082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P08LogArgument = N3.frac (34534397485238912124695376606801331277058161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34534397485238912124695376606801331277058161 : Int) * 1 * (26088651622897043640572477753245104025000000 : Int) = (34534397485238912124695376606801331277058161 : Int) * 26088651622897043640572477753245104025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P08LogArgument / pow2z q11EdgeS003G023082P08LogK) = N3.frac (34534397485238912124695376606801331277058161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26088651622897043640572477753245104025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1455459336960 : Int) * 26088651622897043640572477753245104025000000 ≤ (34534397485238912124695376606801331277058161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16278111027433195523013672489312181735079936 rfl
  have hInt18 : (34534397485238912124695376606801331277058161 : Int) * 1099511627776 < ((1455459336960 : Int)+1) * 26088651622897043640572477753245104025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9810540595463848117558805263932922289920063 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082P08LogArgument / pow2z q11EdgeS003G023082P08LogK)) = N3.frac (1455459336960) 1099511627776 := root129_rdn_cert (1455459336960 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P08LogDown = N3.frac (5685388035) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1455459336960 : Int) * 4294967296 = (5685388035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082P08LogArgument / pow2z q11EdgeS003G023082P08LogK)) = q11EdgeS003G023082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P08LogUp_exact : rup (q11EdgeS003G023082P08LogArgument / pow2z q11EdgeS003G023082P08LogK) = q11EdgeS003G023082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G023082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P08LogArgument = N3.frac (34534397485238912124695376606801331277058161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34534397485238912124695376606801331277058161 : Int) * 1 * (26088651622897043640572477753245104025000000 : Int) = (34534397485238912124695376606801331277058161 : Int) * 26088651622897043640572477753245104025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P08LogArgument / pow2z q11EdgeS003G023082P08LogK) = N3.frac (34534397485238912124695376606801331277058161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26088651622897043640572477753245104025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1455459336961 : Int)-1) * 26088651622897043640572477753245104025000000 < (34534397485238912124695376606801331277058161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16278111027433195523013672489312181735079935 rfl
  have hInt18 : (34534397485238912124695376606801331277058161 : Int) * 1099511627776 ≤ (1455459336961 : Int) * 26088651622897043640572477753245104025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9810540595463848117558805263932922289920064 rfl
  have hBridge19 : (rup (q11EdgeS003G023082P08LogArgument / pow2z q11EdgeS003G023082P08LogK)) = N3.frac (1455459336961) 1099511627776 := root129_rup_cert (1455459336961 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P08LogUp = N3.frac (1455459336961) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1455459336961 : Int) * 1099511627776 = (1455459336961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082P08LogArgument / pow2z q11EdgeS003G023082P08LogK)) = q11EdgeS003G023082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P08LogY_exact : logCoordinate q11EdgeS003G023082P08LogDown = q11EdgeS003G023082P08LogY := by
  have hBridge1 : q11EdgeS003G023082P08LogDown = N3.frac (5685388035) (4294967296) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5685388035 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (1390420739 : Int) * 4294967296 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082P08LogDown - (1 : Rat)) = N3.frac (1390420739) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((5685388035 : Int) * 1 + (1 : Int) * 4294967296) * (4294967296 : Int) = (9980355331 : Int) * 4294967296 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082P08LogDown + (1 : Rat)) = N3.frac (9980355331) (4294967296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1390420739 : Int) * 4294967296 * (9980355331 : Int) = (1390420739 : Int) * 4294967296 * (9980355331 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082P08LogDown - (1 : Rat)) / (q11EdgeS003G023082P08LogDown + (1 : Rat))) = N3.frac (1390420739) (9980355331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082P08LogDown = ((q11EdgeS003G023082P08LogDown - (1 : Rat)) / (q11EdgeS003G023082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082P08LogDown = N3.frac (1390420739) (9980355331) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt23 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1390420739 : Int) * 9980355331 = (1390420739 : Int) * 9980355331 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082P08LogDown = q11EdgeS003G023082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082P08LogH0 : Rat := ((34197701405537729780455919151508213529843778963915009120871358916425061432120308246909157604864107989068 : Rat) / 33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465)
def q11EdgeS003G023082P08LogH1 : Rat := ((115039943335763050402810845820029899050771839330478012885880986872395146614459317443 : Rat) / 341091792290756541008975886970321855724852525889384037182935597954945945668094209065)
def q11EdgeS003G023082P08LogH2 : Rat := ((694512073280116773710708889014868592262031837176128056966725728 : Rat) / 3424358786842102309198163532647951215468927197749755505920741665)
def q11EdgeS003G023082P08LogH3 : Rat := ((997306817177112805873992182892545395869599 : Rat) / 6875705230119951599774272867410155239075653)
def q11EdgeS003G023082P08LogH4 : Rat := ((1113081846346193070260 : Rat) / 9861141760768991836539)
def q11EdgeS003G023082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P08LogP1 : Rat := ((1933269831441306121 : Rat) / 99607492533020119561)
def q11EdgeS003G023082P08LogP2 : Rat := ((3737532241161096181124622194432066641 : Rat) / 9921652568715658874133149880822734832721)
def q11EdgeS003G023082P08LogP3 : Rat := ((7225658325875959513316783631568551054242130798353209561 : Rat) / 988270934153564879999469994992193712978045367315946754955481)
def q11EdgeS003G023082P08LogP4 : Rat := ((13969147253718686422736454160840976590193366452950259863697942290265022881 : Rat) / 98439189694302032037222478202113089675282114253790486921482135051932451852263841)
def q11EdgeS003G023082P08LogP5 : Rat := ((27006130956575509210242095623501472421413127296686259527380412112938941358160716420590354601 : Rat) / 9805280852431740762076209856662731696572981174839509101667904031661095727121340154686320438337093801)
def q11EdgeS003G023082P08LogP6 : Rat := ((52210138242300573925288037088304243906915028622128436362300698544319363033752776825890017217857076349981812721 : Rat) / 976679439292759770796930435281072826556635571149171803903470323848024250822744246389679385176551318579952757830291941361)
theorem q11EdgeS003G023082P08LogH6_exact : hsum (q11EdgeS003G023082P08LogY ^ 2) 6 0 = q11EdgeS003G023082P08LogH6 := by
  have hBridge1 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt2 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge6 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge8 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082P08LogH5_exact : hsum (q11EdgeS003G023082P08LogY ^ 2) 5 1 = q11EdgeS003G023082P08LogH5 := by
  have hBridge1 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt2 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge6 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge8 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1933269831441306121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 99607492533020119561 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH6)) = q11EdgeS003G023082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P08LogY ^ 2) 5 0 q11EdgeS003G023082P08LogH6 q11EdgeS003G023082P08LogH5 q11EdgeS003G023082P08LogH6_exact hBridge32
theorem q11EdgeS003G023082P08LogH4_exact : hsum (q11EdgeS003G023082P08LogY ^ 2) 4 2 = q11EdgeS003G023082P08LogH4 := by
  have hBridge1 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt2 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge6 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge8 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P08LogH4 = N3.frac (1113081846346193070260) (9861141760768991836539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1095682417863221315171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1933269831441306121 : Int) * (1 : Int) * (1095682417863221315171 : Int) = (1933269831441306121 : Int) * 99607492533020119561 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH5) = N3.frac (1933269831441306121) (1095682417863221315171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1095682417863221315171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9861141760768991836539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1095682417863221315171 + (1933269831441306121 : Int) * 9) * (9861141760768991836539 : Int) = (1113081846346193070260 : Int) * 9 * 1095682417863221315171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH5)) = N3.frac (1113081846346193070260) (9861141760768991836539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9861141760768991836539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9861141760768991836539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1113081846346193070260 : Int) * 9861141760768991836539 = (1113081846346193070260 : Int) * 9861141760768991836539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH5)) = q11EdgeS003G023082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P08LogY ^ 2) 4 1 q11EdgeS003G023082P08LogH5 q11EdgeS003G023082P08LogH4 q11EdgeS003G023082P08LogH5_exact hBridge32
theorem q11EdgeS003G023082P08LogH3_exact : hsum (q11EdgeS003G023082P08LogY ^ 2) 3 3 = q11EdgeS003G023082P08LogH3 := by
  have hBridge1 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt2 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge6 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge8 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P08LogH3 = N3.frac (997306817177112805873992182892545395869599) (6875705230119951599774272867410155239075653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P08LogH4 = N3.frac (1113081846346193070260) (9861141760768991836539) := rfl
  have hInt19 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9861141760768991836539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (982243604302850228539181838201450748439379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1933269831441306121 : Int) * (1113081846346193070260 : Int) * (982243604302850228539181838201450748439379 : Int) = (2151887553466082476401477813013521061460 : Int) * 99607492533020119561 * 9861141760768991836539 := rfl
  have hBridge23 : ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH4) = N3.frac (2151887553466082476401477813013521061460) (982243604302850228539181838201450748439379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (982243604302850228539181838201450748439379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6875705230119951599774272867410155239075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 982243604302850228539181838201450748439379 + (2151887553466082476401477813013521061460 : Int) * 7) * (6875705230119951599774272867410155239075653 : Int) = (997306817177112805873992182892545395869599 : Int) * 7 * 982243604302850228539181838201450748439379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH4)) = N3.frac (997306817177112805873992182892545395869599) (6875705230119951599774272867410155239075653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6875705230119951599774272867410155239075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6875705230119951599774272867410155239075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (997306817177112805873992182892545395869599 : Int) * 6875705230119951599774272867410155239075653 = (997306817177112805873992182892545395869599 : Int) * 6875705230119951599774272867410155239075653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH4)) = q11EdgeS003G023082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P08LogY ^ 2) 3 2 q11EdgeS003G023082P08LogH4 q11EdgeS003G023082P08LogH3 q11EdgeS003G023082P08LogH4_exact hBridge32
theorem q11EdgeS003G023082P08LogH2_exact : hsum (q11EdgeS003G023082P08LogY ^ 2) 2 4 = q11EdgeS003G023082P08LogH2 := by
  have hBridge1 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt2 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge6 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge8 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P08LogH2 = N3.frac (694512073280116773710708889014868592262031837176128056966725728) (3424358786842102309198163532647951215468927197749755505920741665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P08LogH3 = N3.frac (997306817177112805873992182892545395869599) (6875705230119951599774272867410155239075653) := rfl
  have hInt19 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6875705230119951599774272867410155239075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (684871757368420461839632706529590243093785439549951101184148333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1933269831441306121 : Int) * (997306817177112805873992182892545395869599 : Int) * (684871757368420461839632706529590243093785439549951101184148333 : Int) = (1928063182339262374215236497055669833649279525235391156515479 : Int) * 99607492533020119561 * 6875705230119951599774272867410155239075653 := rfl
  have hBridge23 : ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH3) = N3.frac (1928063182339262374215236497055669833649279525235391156515479) (684871757368420461839632706529590243093785439549951101184148333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (684871757368420461839632706529590243093785439549951101184148333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3424358786842102309198163532647951215468927197749755505920741665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 684871757368420461839632706529590243093785439549951101184148333 + (1928063182339262374215236497055669833649279525235391156515479 : Int) * 5) * (3424358786842102309198163532647951215468927197749755505920741665 : Int) = (694512073280116773710708889014868592262031837176128056966725728 : Int) * 5 * 684871757368420461839632706529590243093785439549951101184148333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH3)) = N3.frac (694512073280116773710708889014868592262031837176128056966725728) (3424358786842102309198163532647951215468927197749755505920741665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3424358786842102309198163532647951215468927197749755505920741665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3424358786842102309198163532647951215468927197749755505920741665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (694512073280116773710708889014868592262031837176128056966725728 : Int) * 3424358786842102309198163532647951215468927197749755505920741665 = (694512073280116773710708889014868592262031837176128056966725728 : Int) * 3424358786842102309198163532647951215468927197749755505920741665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH3)) = q11EdgeS003G023082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P08LogY ^ 2) 2 3 q11EdgeS003G023082P08LogH3 q11EdgeS003G023082P08LogH2 q11EdgeS003G023082P08LogH3_exact hBridge32
theorem q11EdgeS003G023082P08LogH1_exact : hsum (q11EdgeS003G023082P08LogY ^ 2) 1 5 = q11EdgeS003G023082P08LogH1 := by
  have hBridge1 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt2 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge6 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge8 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P08LogH1 = N3.frac (115039943335763050402810845820029899050771839330478012885880986872395146614459317443) (341091792290756541008975886970321855724852525889384037182935597954945945668094209065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P08LogH2 = N3.frac (694512073280116773710708889014868592262031837176128056966725728) (3424358786842102309198163532647951215468927197749755505920741665) := rfl
  have hInt19 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3424358786842102309198163532647951215468927197749755505920741665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (341091792290756541008975886970321855724852525889384037182935597954945945668094209065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1933269831441306121 : Int) * (694512073280116773710708889014868592262031837176128056966725728 : Int) * (341091792290756541008975886970321855724852525889384037182935597954945945668094209065 : Int) = (1342679238844203399818883496589280475820997367350000491569120887413164725094581088 : Int) * 99607492533020119561 * 3424358786842102309198163532647951215468927197749755505920741665 := rfl
  have hBridge23 : ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH2) = N3.frac (1342679238844203399818883496589280475820997367350000491569120887413164725094581088) (341091792290756541008975886970321855724852525889384037182935597954945945668094209065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (341091792290756541008975886970321855724852525889384037182935597954945945668094209065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (341091792290756541008975886970321855724852525889384037182935597954945945668094209065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 341091792290756541008975886970321855724852525889384037182935597954945945668094209065 + (1342679238844203399818883496589280475820997367350000491569120887413164725094581088 : Int) * 3) * (341091792290756541008975886970321855724852525889384037182935597954945945668094209065 : Int) = (115039943335763050402810845820029899050771839330478012885880986872395146614459317443 : Int) * 3 * 341091792290756541008975886970321855724852525889384037182935597954945945668094209065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH2)) = N3.frac (115039943335763050402810845820029899050771839330478012885880986872395146614459317443) (341091792290756541008975886970321855724852525889384037182935597954945945668094209065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (341091792290756541008975886970321855724852525889384037182935597954945945668094209065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (341091792290756541008975886970321855724852525889384037182935597954945945668094209065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115039943335763050402810845820029899050771839330478012885880986872395146614459317443 : Int) * 341091792290756541008975886970321855724852525889384037182935597954945945668094209065 = (115039943335763050402810845820029899050771839330478012885880986872395146614459317443 : Int) * 341091792290756541008975886970321855724852525889384037182935597954945945668094209065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH2)) = q11EdgeS003G023082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P08LogY ^ 2) 1 4 q11EdgeS003G023082P08LogH2 q11EdgeS003G023082P08LogH1 q11EdgeS003G023082P08LogH2_exact hBridge32
theorem q11EdgeS003G023082P08LogH0_exact : hsum (q11EdgeS003G023082P08LogY ^ 2) 0 6 = q11EdgeS003G023082P08LogH0 := by
  have hBridge1 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt2 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge6 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge8 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P08LogH0 = N3.frac (34197701405537729780455919151508213529843778963915009120871358916425061432120308246909157604864107989068) (33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P08LogH1 = N3.frac (115039943335763050402810845820029899050771839330478012885880986872395146614459317443) (341091792290756541008975886970321855724852525889384037182935597954945945668094209065) := rfl
  have hInt19 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (341091792290756541008975886970321855724852525889384037182935597954945945668094209065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1933269831441306121 : Int) * (115039943335763050402810845820029899050771839330478012885880986872395146614459317443 : Int) * (33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465 : Int) = (222403251861748039861851998171848201218399193096110083592071446719364737644864610921057286026077968603 : Int) * 99607492533020119561 * 341091792290756541008975886970321855724852525889384037182935597954945945668094209065 := rfl
  have hBridge23 : ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH1) = N3.frac (222403251861748039861851998171848201218399193096110083592071446719364737644864610921057286026077968603) (33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465 + (222403251861748039861851998171848201218399193096110083592071446719364737644864610921057286026077968603 : Int) * 1) * (33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465 : Int) = (34197701405537729780455919151508213529843778963915009120871358916425061432120308246909157604864107989068 : Int) * 1 * 33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH1)) = N3.frac (34197701405537729780455919151508213529843778963915009120871358916425061432120308246909157604864107989068) (33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34197701405537729780455919151508213529843778963915009120871358916425061432120308246909157604864107989068 : Int) * 33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465 = (34197701405537729780455919151508213529843778963915009120871358916425061432120308246909157604864107989068 : Int) * 33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P08LogY ^ 2) * q11EdgeS003G023082P08LogH1)) = q11EdgeS003G023082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P08LogY ^ 2) 0 5 q11EdgeS003G023082P08LogH1 q11EdgeS003G023082P08LogH0 q11EdgeS003G023082P08LogH1_exact hBridge32
theorem q11EdgeS003G023082P08LogP0_exact : (q11EdgeS003G023082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P08LogP0 := by
  have hBridge1 : q11EdgeS003G023082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082P08LogP1_exact : (q11EdgeS003G023082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P08LogP1 := by
  have hBridge1 : q11EdgeS003G023082P08LogP1 = N3.frac (1933269831441306121) (99607492533020119561) := rfl
  have hBridge2 : q11EdgeS003G023082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt4 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge8 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge10 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1933269831441306121 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 1 * 99607492533020119561 := rfl
  have hBridge15 : (q11EdgeS003G023082P08LogP0 * (q11EdgeS003G023082P08LogY ^ 2)) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1933269831441306121 : Int) * 99607492533020119561 = (1933269831441306121 : Int) * 99607492533020119561 := rfl
  have hBridge19 : (q11EdgeS003G023082P08LogP0 * (q11EdgeS003G023082P08LogY ^ 2)) = q11EdgeS003G023082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P08LogY ^ 2) 0 q11EdgeS003G023082P08LogP0 q11EdgeS003G023082P08LogP1 q11EdgeS003G023082P08LogP0_exact hBridge19
theorem q11EdgeS003G023082P08LogP2_exact : (q11EdgeS003G023082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P08LogP2 := by
  have hBridge1 : q11EdgeS003G023082P08LogP2 = N3.frac (3737532241161096181124622194432066641) (9921652568715658874133149880822734832721) := rfl
  have hBridge2 : q11EdgeS003G023082P08LogP1 = N3.frac (1933269831441306121) (99607492533020119561) := rfl
  have hBridge3 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt4 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge8 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge10 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge9.trans hBridge8
  have hInt11 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9921652568715658874133149880822734832721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1933269831441306121 : Int) * (1933269831441306121 : Int) * (9921652568715658874133149880822734832721 : Int) = (3737532241161096181124622194432066641 : Int) * 99607492533020119561 * 99607492533020119561 := rfl
  have hBridge15 : (q11EdgeS003G023082P08LogP1 * (q11EdgeS003G023082P08LogY ^ 2)) = N3.frac (3737532241161096181124622194432066641) (9921652568715658874133149880822734832721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9921652568715658874133149880822734832721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9921652568715658874133149880822734832721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3737532241161096181124622194432066641 : Int) * 9921652568715658874133149880822734832721 = (3737532241161096181124622194432066641 : Int) * 9921652568715658874133149880822734832721 := rfl
  have hBridge19 : (q11EdgeS003G023082P08LogP1 * (q11EdgeS003G023082P08LogY ^ 2)) = q11EdgeS003G023082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P08LogY ^ 2) 1 q11EdgeS003G023082P08LogP1 q11EdgeS003G023082P08LogP2 q11EdgeS003G023082P08LogP1_exact hBridge19
theorem q11EdgeS003G023082P08LogP3_exact : (q11EdgeS003G023082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P08LogP3 := by
  have hBridge1 : q11EdgeS003G023082P08LogP3 = N3.frac (7225658325875959513316783631568551054242130798353209561) (988270934153564879999469994992193712978045367315946754955481) := rfl
  have hBridge2 : q11EdgeS003G023082P08LogP2 = N3.frac (3737532241161096181124622194432066641) (9921652568715658874133149880822734832721) := rfl
  have hBridge3 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt4 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge8 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge10 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge9.trans hBridge8
  have hInt11 : (9921652568715658874133149880822734832721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (988270934153564879999469994992193712978045367315946754955481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3737532241161096181124622194432066641 : Int) * (1933269831441306121 : Int) * (988270934153564879999469994992193712978045367315946754955481 : Int) = (7225658325875959513316783631568551054242130798353209561 : Int) * 9921652568715658874133149880822734832721 * 99607492533020119561 := rfl
  have hBridge15 : (q11EdgeS003G023082P08LogP2 * (q11EdgeS003G023082P08LogY ^ 2)) = N3.frac (7225658325875959513316783631568551054242130798353209561) (988270934153564879999469994992193712978045367315946754955481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (988270934153564879999469994992193712978045367315946754955481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (988270934153564879999469994992193712978045367315946754955481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7225658325875959513316783631568551054242130798353209561 : Int) * 988270934153564879999469994992193712978045367315946754955481 = (7225658325875959513316783631568551054242130798353209561 : Int) * 988270934153564879999469994992193712978045367315946754955481 := rfl
  have hBridge19 : (q11EdgeS003G023082P08LogP2 * (q11EdgeS003G023082P08LogY ^ 2)) = q11EdgeS003G023082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P08LogY ^ 2) 2 q11EdgeS003G023082P08LogP2 q11EdgeS003G023082P08LogP3 q11EdgeS003G023082P08LogP2_exact hBridge19
theorem q11EdgeS003G023082P08LogP4_exact : (q11EdgeS003G023082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P08LogP4 := by
  have hBridge1 : q11EdgeS003G023082P08LogP4 = N3.frac (13969147253718686422736454160840976590193366452950259863697942290265022881) (98439189694302032037222478202113089675282114253790486921482135051932451852263841) := rfl
  have hBridge2 : q11EdgeS003G023082P08LogP3 = N3.frac (7225658325875959513316783631568551054242130798353209561) (988270934153564879999469994992193712978045367315946754955481) := rfl
  have hBridge3 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt4 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge8 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge10 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge9.trans hBridge8
  have hInt11 : (988270934153564879999469994992193712978045367315946754955481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98439189694302032037222478202113089675282114253790486921482135051932451852263841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7225658325875959513316783631568551054242130798353209561 : Int) * (1933269831441306121 : Int) * (98439189694302032037222478202113089675282114253790486921482135051932451852263841 : Int) = (13969147253718686422736454160840976590193366452950259863697942290265022881 : Int) * 988270934153564879999469994992193712978045367315946754955481 * 99607492533020119561 := rfl
  have hBridge15 : (q11EdgeS003G023082P08LogP3 * (q11EdgeS003G023082P08LogY ^ 2)) = N3.frac (13969147253718686422736454160840976590193366452950259863697942290265022881) (98439189694302032037222478202113089675282114253790486921482135051932451852263841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98439189694302032037222478202113089675282114253790486921482135051932451852263841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98439189694302032037222478202113089675282114253790486921482135051932451852263841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13969147253718686422736454160840976590193366452950259863697942290265022881 : Int) * 98439189694302032037222478202113089675282114253790486921482135051932451852263841 = (13969147253718686422736454160840976590193366452950259863697942290265022881 : Int) * 98439189694302032037222478202113089675282114253790486921482135051932451852263841 := rfl
  have hBridge19 : (q11EdgeS003G023082P08LogP3 * (q11EdgeS003G023082P08LogY ^ 2)) = q11EdgeS003G023082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P08LogY ^ 2) 3 q11EdgeS003G023082P08LogP3 q11EdgeS003G023082P08LogP4 q11EdgeS003G023082P08LogP3_exact hBridge19
theorem q11EdgeS003G023082P08LogP5_exact : (q11EdgeS003G023082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P08LogP5 := by
  have hBridge1 : q11EdgeS003G023082P08LogP5 = N3.frac (27006130956575509210242095623501472421413127296686259527380412112938941358160716420590354601) (9805280852431740762076209856662731696572981174839509101667904031661095727121340154686320438337093801) := rfl
  have hBridge2 : q11EdgeS003G023082P08LogP4 = N3.frac (13969147253718686422736454160840976590193366452950259863697942290265022881) (98439189694302032037222478202113089675282114253790486921482135051932451852263841) := rfl
  have hBridge3 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt4 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge8 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge10 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge9.trans hBridge8
  have hInt11 : (98439189694302032037222478202113089675282114253790486921482135051932451852263841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9805280852431740762076209856662731696572981174839509101667904031661095727121340154686320438337093801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13969147253718686422736454160840976590193366452950259863697942290265022881 : Int) * (1933269831441306121 : Int) * (9805280852431740762076209856662731696572981174839509101667904031661095727121340154686320438337093801 : Int) = (27006130956575509210242095623501472421413127296686259527380412112938941358160716420590354601 : Int) * 98439189694302032037222478202113089675282114253790486921482135051932451852263841 * 99607492533020119561 := rfl
  have hBridge15 : (q11EdgeS003G023082P08LogP4 * (q11EdgeS003G023082P08LogY ^ 2)) = N3.frac (27006130956575509210242095623501472421413127296686259527380412112938941358160716420590354601) (9805280852431740762076209856662731696572981174839509101667904031661095727121340154686320438337093801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9805280852431740762076209856662731696572981174839509101667904031661095727121340154686320438337093801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9805280852431740762076209856662731696572981174839509101667904031661095727121340154686320438337093801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27006130956575509210242095623501472421413127296686259527380412112938941358160716420590354601 : Int) * 9805280852431740762076209856662731696572981174839509101667904031661095727121340154686320438337093801 = (27006130956575509210242095623501472421413127296686259527380412112938941358160716420590354601 : Int) * 9805280852431740762076209856662731696572981174839509101667904031661095727121340154686320438337093801 := rfl
  have hBridge19 : (q11EdgeS003G023082P08LogP4 * (q11EdgeS003G023082P08LogY ^ 2)) = q11EdgeS003G023082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P08LogY ^ 2) 4 q11EdgeS003G023082P08LogP4 q11EdgeS003G023082P08LogP5 q11EdgeS003G023082P08LogP4_exact hBridge19
theorem q11EdgeS003G023082P08LogP6_exact : (q11EdgeS003G023082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P08LogP6 := by
  have hBridge1 : q11EdgeS003G023082P08LogP6 = N3.frac (52210138242300573925288037088304243906915028622128436362300698544319363033752776825890017217857076349981812721) (976679439292759770796930435281072826556635571149171803903470323848024250822744246389679385176551318579952757830291941361) := rfl
  have hBridge2 : q11EdgeS003G023082P08LogP5 = N3.frac (27006130956575509210242095623501472421413127296686259527380412112938941358160716420590354601) (9805280852431740762076209856662731696572981174839509101667904031661095727121340154686320438337093801) := rfl
  have hBridge3 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hInt4 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge8 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge10 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge9.trans hBridge8
  have hInt11 : (9805280852431740762076209856662731696572981174839509101667904031661095727121340154686320438337093801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (976679439292759770796930435281072826556635571149171803903470323848024250822744246389679385176551318579952757830291941361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27006130956575509210242095623501472421413127296686259527380412112938941358160716420590354601 : Int) * (1933269831441306121 : Int) * (976679439292759770796930435281072826556635571149171803903470323848024250822744246389679385176551318579952757830291941361 : Int) = (52210138242300573925288037088304243906915028622128436362300698544319363033752776825890017217857076349981812721 : Int) * 9805280852431740762076209856662731696572981174839509101667904031661095727121340154686320438337093801 * 99607492533020119561 := rfl
  have hBridge15 : (q11EdgeS003G023082P08LogP5 * (q11EdgeS003G023082P08LogY ^ 2)) = N3.frac (52210138242300573925288037088304243906915028622128436362300698544319363033752776825890017217857076349981812721) (976679439292759770796930435281072826556635571149171803903470323848024250822744246389679385176551318579952757830291941361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (976679439292759770796930435281072826556635571149171803903470323848024250822744246389679385176551318579952757830291941361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (976679439292759770796930435281072826556635571149171803903470323848024250822744246389679385176551318579952757830291941361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52210138242300573925288037088304243906915028622128436362300698544319363033752776825890017217857076349981812721 : Int) * 976679439292759770796930435281072826556635571149171803903470323848024250822744246389679385176551318579952757830291941361 = (52210138242300573925288037088304243906915028622128436362300698544319363033752776825890017217857076349981812721 : Int) * 976679439292759770796930435281072826556635571149171803903470323848024250822744246389679385176551318579952757830291941361 := rfl
  have hBridge19 : (q11EdgeS003G023082P08LogP5 * (q11EdgeS003G023082P08LogY ^ 2)) = q11EdgeS003G023082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P08LogY ^ 2) 5 q11EdgeS003G023082P08LogP5 q11EdgeS003G023082P08LogP6 q11EdgeS003G023082P08LogP5_exact hBridge19
def q11EdgeS003G023082P08LogPositive : QI := ⟨((77091004289 : Rat) / 274877906944), ((38545502149 : Rat) / 137438953472)⟩
theorem q11EdgeS003G023082P08LogPositive_exact : logPos q11EdgeS003G023082P08LogArgument q11EdgeS003G023082P08LogK = q11EdgeS003G023082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082P08LogArgument q11EdgeS003G023082P08LogK q11EdgeS003G023082P08LogDown q11EdgeS003G023082P08LogUp q11EdgeS003G023082P08LogY q11EdgeS003G023082P08LogH0 q11EdgeS003G023082P08LogP6 q11EdgeS003G023082P08LogPositive
    q11EdgeS003G023082P08LogDown_exact q11EdgeS003G023082P08LogUp_exact q11EdgeS003G023082P08LogY_exact q11EdgeS003G023082P08LogH0_exact q11EdgeS003G023082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P08LogDown = N3.frac (5685388035) (4294967296) := rfl
  have hBridge5 : q11EdgeS003G023082P08LogUp = N3.frac (1455459336961) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082P08LogY = N3.frac (1390420739) (9980355331) := rfl
  have hBridge7 : q11EdgeS003G023082P08LogH0 = N3.frac (34197701405537729780455919151508213529843778963915009120871358916425061432120308246909157604864107989068) (33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465) := rfl
  have hBridge8 : q11EdgeS003G023082P08LogP6 = N3.frac (52210138242300573925288037088304243906915028622128436362300698544319363033752776825890017217857076349981812721) (976679439292759770796930435281072826556635571149171803903470323848024250822744246389679385176551318579952757830291941361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (4294967296 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4294967295 rfl
  have hInt11 : (0 : Int) * 4294967296 < (5685388035 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5685388034 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (9980355331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9980355330 rfl
  have hInt15 : (0 : Int) * 9980355331 ≤ (1390420739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1390420739 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G023082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1390420739 : Int) * (34197701405537729780455919151508213529843778963915009120871358916425061432120308246909157604864107989068 : Int) * (339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915 : Int) = (47549193260389108933723826863564303220735185701559361315033695188509973154569117329575225382822623024735732481252 : Int) * 9980355331 * 33975298153675981740594067153336365328625379770818899037279287469705696694475443635988100318838030020465 := rfl
  have hBridge21 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogH0) = N3.frac (47549193260389108933723826863564303220735185701559361315033695188509973154569117329575225382822623024735732481252) (339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (47549193260389108933723826863564303220735185701559361315033695188509973154569117329575225382822623024735732481252 : Int) * (339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915 : Int) = (95098386520778217867447653727128606441470371403118722630067390377019946309138234659150450765645246049471464962504 : Int) * 1 * 339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogH0)) = N3.frac (95098386520778217867447653727128606441470371403118722630067390377019946309138234659150450765645246049471464962504) (339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (976679439292759770796930435281072826556635571149171803903470323848024250822744246389679385176551318579952757830291941361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9747607848623585848175482788193605667923756195942866609322886656016925265516056675504814155227596328584510856339706170248595745491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1390420739 : Int) * (52210138242300573925288037088304243906915028622128436362300698544319363033752776825890017217857076349981812721 : Int) * (9747607848623585848175482788193605667923756195942866609322886656016925265516056675504814155227596328584510856339706170248595745491 : Int) = (72594058998151725057323123316179395069889041306985972239784609010208753001399817897556072072775560094921134680092420819 : Int) * 9980355331 * 976679439292759770796930435281072826556635571149171803903470323848024250822744246389679385176551318579952757830291941361 := rfl
  have hBridge31 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogP6) = N3.frac (72594058998151725057323123316179395069889041306985972239784609010208753001399817897556072072775560094921134680092420819) (9747607848623585848175482788193605667923756195942866609322886656016925265516056675504814155227596328584510856339706170248595745491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (9980355331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1390420739 : Int) * (1390420739 : Int) * (99607492533020119561 : Int) = (1933269831441306121 : Int) * 9980355331 * 9980355331 := rfl
  have hBridge36 : (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) = N3.frac (1933269831441306121) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G023082P08LogY ^ 2) = (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogY) := pow_two q11EdgeS003G023082P08LogY
  have hBridge38 : (q11EdgeS003G023082P08LogY ^ 2) = N3.frac (1933269831441306121) (99607492533020119561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 99607492533020119561 - (1933269831441306121 : Int) * 1) * (99607492533020119561 : Int) = (97674222701578813440 : Int) * 1 * 99607492533020119561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G023082P08LogY ^ 2)) = N3.frac (97674222701578813440) (99607492533020119561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9747607848623585848175482788193605667923756195942866609322886656016925265516056675504814155227596328584510856339706170248595745491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (99607492533020119561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9558417701344078825939289899705170891773543097245492937644253740773439105501302211266339022415338250000893622333380528326720880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (97674222701578813440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (72594058998151725057323123316179395069889041306985972239784609010208753001399817897556072072775560094921134680092420819 : Int) * 99607492533020119561 * (9558417701344078825939289899705170891773543097245492937644253740773439105501302211266339022415338250000893622333380528326720880640 : Int) = (72594058998151725057323123316179395069889041306985972239784609010208753001399817897556072072775560094921134680092420819 : Int) * 9747607848623585848175482788193605667923756195942866609322886656016925265516056675504814155227596328584510856339706170248595745491 * (97674222701578813440 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogP6) / ((1 : Rat) - (q11EdgeS003G023082P08LogY ^ 2))) = N3.frac (72594058998151725057323123316179395069889041306985972239784609010208753001399817897556072072775560094921134680092420819) (9558417701344078825939289899705170891773543097245492937644253740773439105501302211266339022415338250000893622333380528326720880640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9558417701344078825939289899705170891773543097245492937644253740773439105501302211266339022415338250000893622333380528326720880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4779208850672039412969644949852585445886771548622746468822126870386719552750651105633169511207669125000446811166690264163360440320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (72594058998151725057323123316179395069889041306985972239784609010208753001399817897556072072775560094921134680092420819 : Int) * (4779208850672039412969644949852585445886771548622746468822126870386719552750651105633169511207669125000446811166690264163360440320 : Int) = (72594058998151725057323123316179395069889041306985972239784609010208753001399817897556072072775560094921134680092420819 : Int) * 1 * 9558417701344078825939289899705170891773543097245492937644253740773439105501302211266339022415338250000893622333380528326720880640 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogP6) / ((1 : Rat) - (q11EdgeS003G023082P08LogY ^ 2)))) = N3.frac (72594058998151725057323123316179395069889041306985972239784609010208753001399817897556072072775560094921134680092420819) (4779208850672039412969644949852585445886771548622746468822126870386719552750651105633169511207669125000446811166690264163360440320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G023082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G023082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G023082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G023082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1455459336961 : Int) * 4294967296 - (5685388035 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := rfl
  have hBridge70 : (q11EdgeS003G023082P08LogUp - q11EdgeS003G023082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1455459336960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5685388035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 4294967296 * (1455459336960 : Int) = (1 : Int) * 1099511627776 * (5685388035 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G023082P08LogUp - q11EdgeS003G023082P08LogDown) / q11EdgeS003G023082P08LogDown) = N3.frac (1) (1455459336960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4779208850672039412969644949852585445886771548622746468822126870386719552750651105633169511207669125000446811166690264163360440320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((95098386520778217867447653727128606441470371403118722630067390377019946309138234659150450765645246049471464962504 : Int) * 4779208850672039412969644949852585445886771548622746468822126870386719552750651105633169511207669125000446811166690264163360440320 - (72594058998151725057323123316179395069889041306985972239784609010208753001399817897556072072775560094921134680092420819 : Int) * 339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915) * (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Int) = (309622032769607853706610974857238992890818836683462084272811823775838613391101002575465494085223208100629848644002394536234997832603 : Int) * 339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915 * 4779208850672039412969644949852585445886771548622746468822126870386719552750651105633169511207669125000446811166690264163360440320 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogP6) / ((1 : Rat) - (q11EdgeS003G023082P08LogY ^ 2))))) = N3.frac (309622032769607853706610974857238992890818836683462084272811823775838613391101002575465494085223208100629848644002394536234997832603) (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G023082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((309622032769607853706610974857238992890818836683462084272811823775838613391101002575465494085223208100629848644002394536234997832603 : Int) * 1 + (0 : Int) * 1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920) * (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Int) = (309622032769607853706610974857238992890818836683462084272811823775838613391101002575465494085223208100629848644002394536234997832603 : Int) * 1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogP6) / ((1 : Rat) - (q11EdgeS003G023082P08LogY ^ 2))))) + ((q11EdgeS003G023082P08LogK : Rat) * L2.lo)) = N3.frac (309622032769607853706610974857238992890818836683462084272811823775838613391101002575465494085223208100629848644002394536234997832603) (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4779208850672039412969644949852585445886771548622746468822126870386719552750651105633169511207669125000446811166690264163360440320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((95098386520778217867447653727128606441470371403118722630067390377019946309138234659150450765645246049471464962504 : Int) * 4779208850672039412969644949852585445886771548622746468822126870386719552750651105633169511207669125000446811166690264163360440320 + (72594058998151725057323123316179395069889041306985972239784609010208753001399817897556072072775560094921134680092420819 : Int) * 339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915) * (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Int) = (309622032803146308963757071833722275862893717205750821356639342950619102753817446462112209953894113398252157407855958758437696250981 : Int) * 339085548050354541611396657220772588143709875897591957242261104434158751005777072141023860469677932640285901848915 * 4779208850672039412969644949852585445886771548622746468822126870386719552750651105633169511207669125000446811166690264163360440320 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogP6) / ((1 : Rat) - (q11EdgeS003G023082P08LogY ^ 2))))) = N3.frac (309622032803146308963757071833722275862893717205750821356639342950619102753817446462112209953894113398252157407855958758437696250981) (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1455459336960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((309622032803146308963757071833722275862893717205750821356639342950619102753817446462112209953894113398252157407855958758437696250981 : Int) * 1455459336960 + (1 : Int) * 1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920) * (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Int) = (309622032803904830494706295436548327833543165392172962640541622170154593270816171681300761845515118700685977158034562342047569093733 : Int) * 1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 * 1455459336960 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogP6) / ((1 : Rat) - (q11EdgeS003G023082P08LogY ^ 2))))) + ((q11EdgeS003G023082P08LogUp - q11EdgeS003G023082P08LogDown) / q11EdgeS003G023082P08LogDown)) = N3.frac (309622032803904830494706295436548327833543165392172962640541622170154593270816171681300761845515118700685977158034562342047569093733) (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G023082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((309622032803904830494706295436548327833543165392172962640541622170154593270816171681300761845515118700685977158034562342047569093733 : Int) * 1 + (0 : Int) * 1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920) * (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Int) = (309622032803904830494706295436548327833543165392172962640541622170154593270816171681300761845515118700685977158034562342047569093733 : Int) * 1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogP6) / ((1 : Rat) - (q11EdgeS003G023082P08LogY ^ 2))))) + ((q11EdgeS003G023082P08LogUp - q11EdgeS003G023082P08LogDown) / q11EdgeS003G023082P08LogDown)) + ((q11EdgeS003G023082P08LogK : Rat) * L2.hi)) = N3.frac (309622032803904830494706295436548327833543165392172962640541622170154593270816171681300761845515118700685977158034562342047569093733) (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (308364017156 : Int) * 1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 ≤ (309622032769607853706610974857238992890818836683462084272811823775838613391101002575465494085223208100629848644002394536234997832603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1034650162268682562024056707868330401722965792441220515301268773243894588691474809926674032381768337591031518515312745326623649169408 rfl
  have hInt114 : (309622032769607853706610974857238992890818836683462084272811823775838613391101002575465494085223208100629848644002394536234997832603 : Int) * 1099511627776 < ((308364017156 : Int)+1) * 1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69347082236558542371931275547616836276878435290633918996642533815437627993925595474588124707203230284071694864192705695112612544511 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogP6) / ((1 : Rat) - (q11EdgeS003G023082P08LogY ^ 2))))) + ((q11EdgeS003G023082P08LogK : Rat) * L2.lo))) = N3.frac (308364017156) 1099511627776 := root129_rdn_cert (308364017156 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((308364017192 : Int)-1) * 1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 < (309622032803904830494706295436548327833543165392172962640541622170154593270816171681300761845515118700685977158034562342047569093733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104671380659618056969435457016999458280003846487651857149047169801357271498502296109870935060546241390575931627584461254897946329087 rfl
  have hInt118 : (309622032803904830494706295436548327833543165392172962640541622170154593270816171681300761845515118700685977158034562342047569093733 : Int) * 1099511627776 ≤ (308364017192 : Int) * 1103997244505241104395987983415947237999844227731854434297911307059332216685400405401262157088971567875103213379505451021736261713920 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 999325863845623047426552526398947779719840381244202577148864137257974945186898109291391222028425326484527281751920989766838315384832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogP6) / ((1 : Rat) - (q11EdgeS003G023082P08LogY ^ 2))))) + ((q11EdgeS003G023082P08LogUp - q11EdgeS003G023082P08LogDown) / q11EdgeS003G023082P08LogDown)) + ((q11EdgeS003G023082P08LogK : Rat) * L2.hi))) = N3.frac (308364017192) 1099511627776 := root129_rup_cert (308364017192 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G023082P08LogPositive.lo = N3.frac (77091004289) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G023082P08LogPositive.hi = N3.frac (38545502149) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (308364017156 : Int) * 274877906944 = (77091004289 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogP6) / ((1 : Rat) - (q11EdgeS003G023082P08LogY ^ 2))))) + ((q11EdgeS003G023082P08LogK : Rat) * L2.lo))) = q11EdgeS003G023082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (308364017192 : Int) * 137438953472 = (38545502149 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P08LogY * q11EdgeS003G023082P08LogP6) / ((1 : Rat) - (q11EdgeS003G023082P08LogY ^ 2))))) + ((q11EdgeS003G023082P08LogUp - q11EdgeS003G023082P08LogDown) / q11EdgeS003G023082P08LogDown)) + ((q11EdgeS003G023082P08LogK : Rat) * L2.hi))) = q11EdgeS003G023082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G023082P08LogValue : QI := ⟨((77091004289 : Rat) / 274877906944), ((38545502149 : Rat) / 137438953472)⟩
theorem q11EdgeS003G023082P08LogValue_exact : logI q11EdgeS003G023082P08LogArgument = q11EdgeS003G023082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082P08LogArgument q11EdgeS003G023082P08LogK q11EdgeS003G023082P08LogPositive q11EdgeS003G023082P08LogValue q11EdgeS003G023082P08LogK_exact q11EdgeS003G023082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P08LogArgument = N3.frac (34534397485238912124695376606801331277058161) (26088651622897043640572477753245104025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt7 : (0 : Int) * 26088651622897043640572477753245104025000000 < (34534397485238912124695376606801331277058161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34534397485238912124695376606801331277058160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P08LogPositive.lo = N3.frac (77091004289) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G023082P08LogPositive.hi = N3.frac (38545502149) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G023082P08LogValue.lo = N3.frac (77091004289) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G023082P08LogValue.hi = N3.frac (38545502149) (137438953472) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (77091004289 : Int) * 274877906944 = (77091004289 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G023082P08LogPositive.lo = q11EdgeS003G023082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38545502149 : Int) * 137438953472 = (38545502149 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G023082P08LogPositive.hi = q11EdgeS003G023082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082P08AtanMagnitude : Rat := ((5631191286860848038119 : Rat) / 1680500573050000000000)
def q11EdgeS003G023082P08AtanReduced : Rat := ((1680500573050000000000 : Rat) / 5631191286860848038119)
def q11EdgeS003G023082P08AtanRatio : Rat := ((1090811005339151961881 : Rat) / 24205265720493392152476)
def q11EdgeS003G023082P08AtanDown : Rat := ((49549523559 : Rat) / 1099511627776)
def q11EdgeS003G023082P08AtanUp : Rat := ((6193690445 : Rat) / 137438953472)
def q11EdgeS003G023082P08AtanIndex : Nat := 1
theorem q11EdgeS003G023082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082P08AtanArgument = q11EdgeS003G023082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082P08AtanArgument = N3.frac (5631191286860848038119) (1680500573050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (0 : Int) * 1680500573050000000000 ≤ (5631191286860848038119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5631191286860848038119 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082P08AtanMagnitude = N3.frac (5631191286860848038119) (1680500573050000000000) := rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5631191286860848038119 : Int) * 1680500573050000000000 = (5631191286860848038119 : Int) * 1680500573050000000000 := rfl
  have hBridge11 : q11EdgeS003G023082P08AtanArgument = q11EdgeS003G023082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082P08AtanMagnitude = q11EdgeS003G023082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G023082P08AtanMagnitude = N3.frac (5631191286860848038119) (1680500573050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (1 : Int) * 1680500573050000000000 < (5631191286860848038119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3950690713810848038118 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5631191286860848038119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5631191286860848038119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1680500573050000000000 * (5631191286860848038119 : Int) = (1680500573050000000000 : Int) * 1 * (5631191286860848038119 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082P08AtanMagnitude) = N3.frac (1680500573050000000000) (5631191286860848038119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082P08AtanReduced = N3.frac (1680500573050000000000) (5631191286860848038119) := rfl
  have hInt14 : (5631191286860848038119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5631191286860848038119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1680500573050000000000 : Int) * 5631191286860848038119 = (1680500573050000000000 : Int) * 5631191286860848038119 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082P08AtanMagnitude) = q11EdgeS003G023082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082P08AtanIndex_exact : atIdx q11EdgeS003G023082P08AtanReduced = q11EdgeS003G023082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G023082P08AtanReduced = N3.frac (1680500573050000000000) (5631191286860848038119) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5631191286860848038119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5631191286860848038118 rfl
  have hInt12 : (1 : Int) * 5631191286860848038119 ≤ (1680500573050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7812813297539151961881 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G023082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5631191286860848038119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5631191286860848038118 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1680500573050000000000 : Int) * 8 < (3 : Int) * 5631191286860848038119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3449569276182544114356 rfl
  have hBridge25 : q11EdgeS003G023082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G023082P08AtanIndex]
theorem q11EdgeS003G023082P08AtanRatio_exact : (q11EdgeS003G023082P08AtanReduced - (q11EdgeS003G023082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082P08AtanReduced * ((q11EdgeS003G023082P08AtanIndex : Rat) / 4)) = q11EdgeS003G023082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G023082P08AtanReduced = N3.frac (1680500573050000000000) (5631191286860848038119) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G023082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G023082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G023082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5631191286860848038119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22524765147443392152476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1680500573050000000000 : Int) * 4 - (1 : Int) * 5631191286860848038119) * (22524765147443392152476 : Int) = (1090811005339151961881 : Int) * 5631191286860848038119 * 4 := rfl
  have hBridge16 : (q11EdgeS003G023082P08AtanReduced - ((q11EdgeS003G023082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1090811005339151961881) (22524765147443392152476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5631191286860848038119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5631191286860848038119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1680500573050000000000 : Int) * (1 : Int) * (5631191286860848038119 : Int) = (420125143262500000000 : Int) * 5631191286860848038119 * 4 := rfl
  have hBridge22 : (q11EdgeS003G023082P08AtanReduced * ((q11EdgeS003G023082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (420125143262500000000) (5631191286860848038119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5631191286860848038119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5631191286860848038119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5631191286860848038119 + (420125143262500000000 : Int) * 1) * (5631191286860848038119 : Int) = (6051316430123348038119 : Int) * 1 * 5631191286860848038119 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082P08AtanReduced * ((q11EdgeS003G023082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6051316430123348038119) (5631191286860848038119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22524765147443392152476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5631191286860848038119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24205265720493392152476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6051316430123348038119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1090811005339151961881 : Int) * 5631191286860848038119 * (24205265720493392152476 : Int) = (1090811005339151961881 : Int) * 22524765147443392152476 * (6051316430123348038119 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082P08AtanReduced - ((q11EdgeS003G023082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P08AtanReduced * ((q11EdgeS003G023082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1090811005339151961881) (24205265720493392152476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082P08AtanRatio = N3.frac (1090811005339151961881) (24205265720493392152476) := rfl
  have hInt35 : (24205265720493392152476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24205265720493392152476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1090811005339151961881 : Int) * 24205265720493392152476 = (1090811005339151961881 : Int) * 24205265720493392152476 := rfl
  have hBridge38 : ((q11EdgeS003G023082P08AtanReduced - ((q11EdgeS003G023082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P08AtanReduced * ((q11EdgeS003G023082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082P08AtanDown_exact : rdn q11EdgeS003G023082P08AtanRatio = q11EdgeS003G023082P08AtanDown := by
  have hBridge1 : q11EdgeS003G023082P08AtanRatio = N3.frac (1090811005339151961881) (24205265720493392152476) := rfl
  have hInt2 : 0 < (24205265720493392152476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49549523559 : Int) * 24205265720493392152476 ≤ (1090811005339151961881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6983556988266930624572 rfl
  have hInt4 : (1090811005339151961881 : Int) * 1099511627776 < ((49549523559 : Int)+1) * 24205265720493392152476 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17221708732226461527903 rfl
  have hBridge5 : (rdn q11EdgeS003G023082P08AtanRatio) = N3.frac (49549523559) 1099511627776 := root129_rdn_cert (49549523559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49549523559 : Int) * 1099511627776 = (49549523559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082P08AtanRatio) = q11EdgeS003G023082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082P08AtanUp_exact : rup q11EdgeS003G023082P08AtanRatio = q11EdgeS003G023082P08AtanUp := by
  have hBridge1 : q11EdgeS003G023082P08AtanRatio = N3.frac (1090811005339151961881) (24205265720493392152476) := rfl
  have hInt2 : 0 < (24205265720493392152476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49549523560 : Int)-1) * 24205265720493392152476 < (1090811005339151961881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6983556988266930624571 rfl
  have hInt4 : (1090811005339151961881 : Int) * 1099511627776 ≤ (49549523560 : Int) * 24205265720493392152476 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17221708732226461527904 rfl
  have hBridge5 : (rup q11EdgeS003G023082P08AtanRatio) = N3.frac (49549523560) 1099511627776 := root129_rup_cert (49549523560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P08AtanUp = N3.frac (6193690445) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49549523560 : Int) * 137438953472 = (6193690445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082P08AtanRatio) = q11EdgeS003G023082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082P08AtanH0 : Rat := ((993494018857490031181430603413007383999275339273168141056083831902462107378940591635059243812274117260842894608265406364237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G023082P08AtanH1 : Rat := ((821354408941932095542650827263024599064112380811690675595125971008710342772848661467609731781739049 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G023082P08AtanH2 : Rat := ((135850183457174196040809402803367510585205387771014940582784406277835959277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G023082P08AtanH3 : Rat := ((16051166455445210247780809571682764197269169677095 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G023082P08AtanH4 : Rat := ((13276087618196605857529607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G023082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P08AtanP1 : Rat := ((2455155284923896026481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G023082P08AtanP2 : Rat := ((6027787473089737079416446018955380653243361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G023082P08AtanP3 : Rat := ((14799154270954324691559570883552931382197516889035887332993442641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G023082P08AtanP4 : Rat := ((36334221820737557815348171669902121634911672781447633446912663139364707191248690576321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G023082P08AtanP5 : Rat := ((89206156726780959013066234725419480616134936863336572276667108069706892395207749335218219790321241767556401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G023082P08AtanP6 : Rat := ((219014967135505629569031248418320344574122384124185041119665629144479322130905329908379575908587751320369909934747975904957054881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G023082P08AtanH6_exact : hsum (-q11EdgeS003G023082P08AtanDown ^ 2) 6 0 = q11EdgeS003G023082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49549523559 : Int) * (49549523559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08AtanDown ^ 2) = (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) := pow_two q11EdgeS003G023082P08AtanDown
  have hBridge8 : (q11EdgeS003G023082P08AtanDown ^ 2) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P08AtanDown ^ 2)) = N3.frac (-2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082P08AtanH5_exact : hsum (-q11EdgeS003G023082P08AtanDown ^ 2) 5 1 = q11EdgeS003G023082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49549523559 : Int) * (49549523559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08AtanDown ^ 2) = (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) := pow_two q11EdgeS003G023082P08AtanDown
  have hBridge8 : (q11EdgeS003G023082P08AtanDown ^ 2) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P08AtanDown ^ 2)) = N3.frac (-2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2455155284923896026481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH6)) = q11EdgeS003G023082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P08AtanDown ^ 2) 5 0 q11EdgeS003G023082P08AtanH6 q11EdgeS003G023082P08AtanH5 q11EdgeS003G023082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_89ba58c72435ca03 : q11EdgeS003G023082P08AtanH4 = N3.frac (13276087618196605857529607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanH4_exact : hsum (-q11EdgeS003G023082P08AtanDown ^ 2) 4 2 = q11EdgeS003G023082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49549523559 : Int) * (49549523559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08AtanDown ^ 2) = (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) := pow_two q11EdgeS003G023082P08AtanDown
  have hBridge8 : (q11EdgeS003G023082P08AtanDown ^ 2) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P08AtanDown ^ 2)) = N3.frac (-2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P08AtanH4 = N3.frac (13276087618196605857529607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_89ba58c72435ca03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2455155284923896026481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2455155284923896026481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH5) = N3.frac (-2455155284923896026481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2455155284923896026481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13276087618196605857529607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH5)) = N3.frac (13276087618196605857529607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13276087618196605857529607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13276087618196605857529607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH5)) = q11EdgeS003G023082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P08AtanDown ^ 2) 4 1 q11EdgeS003G023082P08AtanH5 q11EdgeS003G023082P08AtanH4 q11EdgeS003G023082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a7200da6d3dd964f : q11EdgeS003G023082P08AtanH3 = N3.frac (16051166455445210247780809571682764197269169677095) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanH3_exact : hsum (-q11EdgeS003G023082P08AtanDown ^ 2) 3 3 = q11EdgeS003G023082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49549523559 : Int) * (49549523559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08AtanDown ^ 2) = (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) := pow_two q11EdgeS003G023082P08AtanDown
  have hBridge8 : (q11EdgeS003G023082P08AtanDown ^ 2) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P08AtanDown ^ 2)) = N3.frac (-2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P08AtanH3 = N3.frac (16051166455445210247780809571682764197269169677095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7200da6d3dd964f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P08AtanH4 = N3.frac (13276087618196605857529607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_89ba58c72435ca03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2455155284923896026481 : Int) * (13276087618196605857529607 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3621650742103121779960512599478431278012613663 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH4) = N3.frac (-3621650742103121779960512599478431278012613663) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3621650742103121779960512599478431278012613663 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16051166455445210247780809571682764197269169677095 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH4)) = N3.frac (16051166455445210247780809571682764197269169677095) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16051166455445210247780809571682764197269169677095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16051166455445210247780809571682764197269169677095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH4)) = q11EdgeS003G023082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P08AtanDown ^ 2) 3 2 q11EdgeS003G023082P08AtanH4 q11EdgeS003G023082P08AtanH3 q11EdgeS003G023082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fc16f1e7d00977ed : q11EdgeS003G023082P08AtanH2 = N3.frac (135850183457174196040809402803367510585205387771014940582784406277835959277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanH2_exact : hsum (-q11EdgeS003G023082P08AtanDown ^ 2) 2 4 = q11EdgeS003G023082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49549523559 : Int) * (49549523559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08AtanDown ^ 2) = (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) := pow_two q11EdgeS003G023082P08AtanDown
  have hBridge8 : (q11EdgeS003G023082P08AtanDown ^ 2) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P08AtanDown ^ 2)) = N3.frac (-2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P08AtanH2 = N3.frac (135850183457174196040809402803367510585205387771014940582784406277835959277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc16f1e7d00977ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P08AtanH3 = N3.frac (16051166455445210247780809571682764197269169677095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7200da6d3dd964f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2455155284923896026481 : Int) * (16051166455445210247780809571682764197269169677095 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-39408106152279467420900950767443026702174457681543838515854244339152695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH3) = N3.frac (-39408106152279467420900950767443026702174457681543838515854244339152695) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-39408106152279467420900950767443026702174457681543838515854244339152695 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135850183457174196040809402803367510585205387771014940582784406277835959277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH3)) = N3.frac (135850183457174196040809402803367510585205387771014940582784406277835959277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135850183457174196040809402803367510585205387771014940582784406277835959277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135850183457174196040809402803367510585205387771014940582784406277835959277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH3)) = q11EdgeS003G023082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P08AtanDown ^ 2) 2 3 q11EdgeS003G023082P08AtanH3 q11EdgeS003G023082P08AtanH2 q11EdgeS003G023082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ae05f4f5b8438f61 : q11EdgeS003G023082P08AtanH1 = N3.frac (821354408941932095542650827263024599064112380811690675595125971008710342772848661467609731781739049) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanH1_exact : hsum (-q11EdgeS003G023082P08AtanDown ^ 2) 1 5 = q11EdgeS003G023082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49549523559 : Int) * (49549523559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08AtanDown ^ 2) = (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) := pow_two q11EdgeS003G023082P08AtanDown
  have hBridge8 : (q11EdgeS003G023082P08AtanDown ^ 2) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P08AtanDown ^ 2)) = N3.frac (-2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P08AtanH1 = N3.frac (821354408941932095542650827263024599064112380811690675595125971008710342772848661467609731781739049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae05f4f5b8438f61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P08AtanH2 = N3.frac (135850183457174196040809402803367510585205387771014940582784406277835959277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc16f1e7d00977ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2455155284923896026481 : Int) * (135850183457174196040809402803367510585205387771014940582784406277835959277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-333533295872762059810843204084321685976286765206880278161682667614750550899316763743557229614237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH2) = N3.frac (-333533295872762059810843204084321685976286765206880278161682667614750550899316763743557229614237) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-333533295872762059810843204084321685976286765206880278161682667614750550899316763743557229614237 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821354408941932095542650827263024599064112380811690675595125971008710342772848661467609731781739049 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH2)) = N3.frac (821354408941932095542650827263024599064112380811690675595125971008710342772848661467609731781739049) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821354408941932095542650827263024599064112380811690675595125971008710342772848661467609731781739049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821354408941932095542650827263024599064112380811690675595125971008710342772848661467609731781739049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH2)) = q11EdgeS003G023082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P08AtanDown ^ 2) 1 4 q11EdgeS003G023082P08AtanH2 q11EdgeS003G023082P08AtanH1 q11EdgeS003G023082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_60e9c68b0a80056f : q11EdgeS003G023082P08AtanH0 = N3.frac (993494018857490031181430603413007383999275339273168141056083831902462107378940591635059243812274117260842894608265406364237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanH0_exact : hsum (-q11EdgeS003G023082P08AtanDown ^ 2) 0 6 = q11EdgeS003G023082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49549523559 : Int) * (49549523559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P08AtanDown ^ 2) = (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) := pow_two q11EdgeS003G023082P08AtanDown
  have hBridge8 : (q11EdgeS003G023082P08AtanDown ^ 2) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P08AtanDown ^ 2)) = N3.frac (-2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P08AtanH0 = N3.frac (993494018857490031181430603413007383999275339273168141056083831902462107378940591635059243812274117260842894608265406364237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60e9c68b0a80056f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P08AtanH1 = N3.frac (821354408941932095542650827263024599064112380811690675595125971008710342772848661467609731781739049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae05f4f5b8438f61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2455155284923896026481 : Int) * (821354408941932095542650827263024599064112380811690675595125971008710342772848661467609731781739049 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-672184205969775836098277808152187617661390966082911383720020365687227097543268297354217200578947841979826601242378585523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH1) = N3.frac (-672184205969775836098277808152187617661390966082911383720020365687227097543268297354217200578947841979826601242378585523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-672184205969775836098277808152187617661390966082911383720020365687227097543268297354217200578947841979826601242378585523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993494018857490031181430603413007383999275339273168141056083831902462107378940591635059243812274117260842894608265406364237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH1)) = N3.frac (993494018857490031181430603413007383999275339273168141056083831902462107378940591635059243812274117260842894608265406364237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993494018857490031181430603413007383999275339273168141056083831902462107378940591635059243812274117260842894608265406364237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993494018857490031181430603413007383999275339273168141056083831902462107378940591635059243812274117260842894608265406364237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P08AtanDown ^ 2)) * q11EdgeS003G023082P08AtanH1)) = q11EdgeS003G023082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P08AtanDown ^ 2) 0 5 q11EdgeS003G023082P08AtanH1 q11EdgeS003G023082P08AtanH0 q11EdgeS003G023082P08AtanH1_exact hBridge33
theorem q11EdgeS003G023082P08AtanP0_exact : (q11EdgeS003G023082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G023082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_791e33a6e1a377de : q11EdgeS003G023082P08AtanP1 = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanP1_exact : (q11EdgeS003G023082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G023082P08AtanP1 = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_791e33a6e1a377de
  have hBridge2 : q11EdgeS003G023082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49549523559 : Int) * (49549523559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P08AtanDown ^ 2) = (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) := pow_two q11EdgeS003G023082P08AtanDown
  have hBridge10 : (q11EdgeS003G023082P08AtanDown ^ 2) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2455155284923896026481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P08AtanP0 * (q11EdgeS003G023082P08AtanDown ^ 2)) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2455155284923896026481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2455155284923896026481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P08AtanP0 * (q11EdgeS003G023082P08AtanDown ^ 2)) = q11EdgeS003G023082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P08AtanDown ^ 2) 0 q11EdgeS003G023082P08AtanP0 q11EdgeS003G023082P08AtanP1 q11EdgeS003G023082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a5f60ef789615ad : q11EdgeS003G023082P08AtanP2 = N3.frac (6027787473089737079416446018955380653243361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanP2_exact : (q11EdgeS003G023082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G023082P08AtanP2 = N3.frac (6027787473089737079416446018955380653243361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9a5f60ef789615ad
  have hBridge2 : q11EdgeS003G023082P08AtanP1 = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_791e33a6e1a377de
  have hBridge3 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49549523559 : Int) * (49549523559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P08AtanDown ^ 2) = (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) := pow_two q11EdgeS003G023082P08AtanDown
  have hBridge10 : (q11EdgeS003G023082P08AtanDown ^ 2) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2455155284923896026481 : Int) * (2455155284923896026481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6027787473089737079416446018955380653243361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P08AtanP1 * (q11EdgeS003G023082P08AtanDown ^ 2)) = N3.frac (6027787473089737079416446018955380653243361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6027787473089737079416446018955380653243361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6027787473089737079416446018955380653243361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P08AtanP1 * (q11EdgeS003G023082P08AtanDown ^ 2)) = q11EdgeS003G023082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P08AtanDown ^ 2) 1 q11EdgeS003G023082P08AtanP1 q11EdgeS003G023082P08AtanP2 q11EdgeS003G023082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_214ad4dde0fcfe1d : q11EdgeS003G023082P08AtanP3 = N3.frac (14799154270954324691559570883552931382197516889035887332993442641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanP3_exact : (q11EdgeS003G023082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G023082P08AtanP3 = N3.frac (14799154270954324691559570883552931382197516889035887332993442641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_214ad4dde0fcfe1d
  have hBridge2 : q11EdgeS003G023082P08AtanP2 = N3.frac (6027787473089737079416446018955380653243361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9a5f60ef789615ad
  have hBridge3 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49549523559 : Int) * (49549523559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P08AtanDown ^ 2) = (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) := pow_two q11EdgeS003G023082P08AtanDown
  have hBridge10 : (q11EdgeS003G023082P08AtanDown ^ 2) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6027787473089737079416446018955380653243361 : Int) * (2455155284923896026481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14799154270954324691559570883552931382197516889035887332993442641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P08AtanP2 * (q11EdgeS003G023082P08AtanDown ^ 2)) = N3.frac (14799154270954324691559570883552931382197516889035887332993442641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14799154270954324691559570883552931382197516889035887332993442641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14799154270954324691559570883552931382197516889035887332993442641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P08AtanP2 * (q11EdgeS003G023082P08AtanDown ^ 2)) = q11EdgeS003G023082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P08AtanDown ^ 2) 2 q11EdgeS003G023082P08AtanP2 q11EdgeS003G023082P08AtanP3 q11EdgeS003G023082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4a55a6d3165f3f73 : q11EdgeS003G023082P08AtanP4 = N3.frac (36334221820737557815348171669902121634911672781447633446912663139364707191248690576321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanP4_exact : (q11EdgeS003G023082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G023082P08AtanP4 = N3.frac (36334221820737557815348171669902121634911672781447633446912663139364707191248690576321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a55a6d3165f3f73
  have hBridge2 : q11EdgeS003G023082P08AtanP3 = N3.frac (14799154270954324691559570883552931382197516889035887332993442641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_214ad4dde0fcfe1d
  have hBridge3 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49549523559 : Int) * (49549523559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P08AtanDown ^ 2) = (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) := pow_two q11EdgeS003G023082P08AtanDown
  have hBridge10 : (q11EdgeS003G023082P08AtanDown ^ 2) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14799154270954324691559570883552931382197516889035887332993442641 : Int) * (2455155284923896026481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (36334221820737557815348171669902121634911672781447633446912663139364707191248690576321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P08AtanP3 * (q11EdgeS003G023082P08AtanDown ^ 2)) = N3.frac (36334221820737557815348171669902121634911672781447633446912663139364707191248690576321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36334221820737557815348171669902121634911672781447633446912663139364707191248690576321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (36334221820737557815348171669902121634911672781447633446912663139364707191248690576321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P08AtanP3 * (q11EdgeS003G023082P08AtanDown ^ 2)) = q11EdgeS003G023082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P08AtanDown ^ 2) 3 q11EdgeS003G023082P08AtanP3 q11EdgeS003G023082P08AtanP4 q11EdgeS003G023082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_590064f293f4a183 : q11EdgeS003G023082P08AtanP5 = N3.frac (89206156726780959013066234725419480616134936863336572276667108069706892395207749335218219790321241767556401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanP5_exact : (q11EdgeS003G023082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G023082P08AtanP5 = N3.frac (89206156726780959013066234725419480616134936863336572276667108069706892395207749335218219790321241767556401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_590064f293f4a183
  have hBridge2 : q11EdgeS003G023082P08AtanP4 = N3.frac (36334221820737557815348171669902121634911672781447633446912663139364707191248690576321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a55a6d3165f3f73
  have hBridge3 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49549523559 : Int) * (49549523559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P08AtanDown ^ 2) = (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) := pow_two q11EdgeS003G023082P08AtanDown
  have hBridge10 : (q11EdgeS003G023082P08AtanDown ^ 2) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36334221820737557815348171669902121634911672781447633446912663139364707191248690576321 : Int) * (2455155284923896026481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (89206156726780959013066234725419480616134936863336572276667108069706892395207749335218219790321241767556401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P08AtanP4 * (q11EdgeS003G023082P08AtanDown ^ 2)) = N3.frac (89206156726780959013066234725419480616134936863336572276667108069706892395207749335218219790321241767556401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89206156726780959013066234725419480616134936863336572276667108069706892395207749335218219790321241767556401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (89206156726780959013066234725419480616134936863336572276667108069706892395207749335218219790321241767556401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P08AtanP4 * (q11EdgeS003G023082P08AtanDown ^ 2)) = q11EdgeS003G023082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P08AtanDown ^ 2) 4 q11EdgeS003G023082P08AtanP4 q11EdgeS003G023082P08AtanP5 q11EdgeS003G023082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b04ab5d22578d646 : q11EdgeS003G023082P08AtanP6 = N3.frac (219014967135505629569031248418320344574122384124185041119665629144479322130905329908379575908587751320369909934747975904957054881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanP6_exact : (q11EdgeS003G023082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G023082P08AtanP6 = N3.frac (219014967135505629569031248418320344574122384124185041119665629144479322130905329908379575908587751320369909934747975904957054881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b04ab5d22578d646
  have hBridge2 : q11EdgeS003G023082P08AtanP5 = N3.frac (89206156726780959013066234725419480616134936863336572276667108069706892395207749335218219790321241767556401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_590064f293f4a183
  have hBridge3 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49549523559 : Int) * (49549523559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2455155284923896026481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P08AtanDown ^ 2) = (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanDown) := pow_two q11EdgeS003G023082P08AtanDown
  have hBridge10 : (q11EdgeS003G023082P08AtanDown ^ 2) = N3.frac (2455155284923896026481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89206156726780959013066234725419480616134936863336572276667108069706892395207749335218219790321241767556401 : Int) * (2455155284923896026481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (219014967135505629569031248418320344574122384124185041119665629144479322130905329908379575908587751320369909934747975904957054881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P08AtanP5 * (q11EdgeS003G023082P08AtanDown ^ 2)) = N3.frac (219014967135505629569031248418320344574122384124185041119665629144479322130905329908379575908587751320369909934747975904957054881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219014967135505629569031248418320344574122384124185041119665629144479322130905329908379575908587751320369909934747975904957054881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (219014967135505629569031248418320344574122384124185041119665629144479322130905329908379575908587751320369909934747975904957054881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P08AtanP5 * (q11EdgeS003G023082P08AtanDown ^ 2)) = q11EdgeS003G023082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P08AtanDown ^ 2) 5 q11EdgeS003G023082P08AtanP5 q11EdgeS003G023082P08AtanP6 q11EdgeS003G023082P08AtanP5_exact hBridge19
def q11EdgeS003G023082P08AtanSeries : QI := ⟨((773655727780173444860665397052657585788002498426872308720471952613684988417317266262023291048714801304437340088369164537774368167570514050092415972244674101689 : Rat) / (5005 * 2 ^ 520)), ((773655727795797804711104139038569621958154758226418000951555801534861862008619240527456311746922602596589370561712261468013709173169529487647384336414046371399 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G023082P08AtanShifted : QI := ⟨((475137942667175894244147130482667596388606033728783287826406086139485586414630537084753790947790545457391359856537726696642057030896807551818032125321494784618809400178489961 : Rat) / (477313995361328125 * 2 ^ 520)), ((475137942668665949317389037056427222566740634682738753647054028930317544915046459619568307428342557885009905529417296415756428239480007733019086117984683153606077181588424087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G023082P08AtanPositive : QI := ⟨((2098347943826944820679607477150839272647640789087475308340477340699973249994364835114721242316089370057954186248121936296491262367156891756659110768528088417892247233094466153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2098347943828434875761041043720858993855483397257741841039547430211027978130462694298196333622144080559168115327047081168875727502769311015560730945697354982995469654796813719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G023082P08AtanValue : QI := ⟨((1408235915803 : Rat) / 1099511627776), ((1408235915805 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b0d0487b6c02656c : q11EdgeS003G023082P08AtanSeries.lo = N3.frac (773655727780173444860665397052657585788002498426872308720471952613684988417317266262023291048714801304437340088369164537774368167570514050092415972244674101689) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e6f73c836f39f1b : q11EdgeS003G023082P08AtanSeries.hi = N3.frac (773655727795797804711104139038569621958154758226418000951555801534861862008619240527456311746922602596589370561712261468013709173169529487647384336414046371399) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanSeries_exact : atser q11EdgeS003G023082P08AtanRatio = q11EdgeS003G023082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082P08AtanRatio q11EdgeS003G023082P08AtanDown q11EdgeS003G023082P08AtanUp q11EdgeS003G023082P08AtanH0 q11EdgeS003G023082P08AtanP6 q11EdgeS003G023082P08AtanSeries
    q11EdgeS003G023082P08AtanDown_exact q11EdgeS003G023082P08AtanUp_exact q11EdgeS003G023082P08AtanH0_exact q11EdgeS003G023082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P08AtanDown = N3.frac (49549523559) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082P08AtanUp = N3.frac (6193690445) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G023082P08AtanH0 = N3.frac (993494018857490031181430603413007383999275339273168141056083831902462107378940591635059243812274117260842894608265406364237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60e9c68b0a80056f
  have hBridge7 : q11EdgeS003G023082P08AtanP6 = N3.frac (219014967135505629569031248418320344574122384124185041119665629144479322130905329908379575908587751320369909934747975904957054881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b04ab5d22578d646
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (49549523559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49549523559 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G023082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (49549523559 : Int) * (993494018857490031181430603413007383999275339273168141056083831902462107378940591635059243812274117260842894608265406364237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (49227155293104792563631940287136395180513053062243562741826660969130041979677604585682766331637001346582063554590000828769469766559483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanH0) = N3.frac (49227155293104792563631940287136395180513053062243562741826660969130041979677604585682766331637001346582063554590000828769469766559483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49549523559 : Int) * (219014967135505629569031248418320344574122384124185041119665629144479322130905329908379575908587751320369909934747975904957054881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10852087273854346937707840860310745400684474893910554276634255829496935186713643726293921107996997614467502208906502984830233935709365441479 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanP6) = N3.frac (10852087273854346937707840860310745400684474893910554276634255829496935186713643726293921107996997614467502208906502984830233935709365441479) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10852087273854346937707840860310745400684474893910554276634255829496935186713643726293921107996997614467502208906502984830233935709365441479 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10852087273854346937707840860310745400684474893910554276634255829496935186713643726293921107996997614467502208906502984830233935709365441479 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanP6) / (13 : Rat)) = N3.frac (10852087273854346937707840860310745400684474893910554276634255829496935186713643726293921107996997614467502208906502984830233935709365441479) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((49227155293104792563631940287136395180513053062243562741826660969130041979677604585682766331637001346582063554590000828769469766559483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10852087273854346937707840860310745400684474893910554276634255829496935186713643726293921107996997614467502208906502984830233935709365441479 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (773655727780173444860665397052657585788002498426872308720471952613684988417317266262023291048714801304437340088369164537774368167570514050092415972244674101689 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanH0) - ((q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanP6) / (13 : Rat))) = N3.frac (773655727780173444860665397052657585788002498426872308720471952613684988417317266262023291048714801304437340088369164537774368167570514050092415972244674101689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((49227155293104792563631940287136395180513053062243562741826660969130041979677604585682766331637001346582063554590000828769469766559483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10852087273854346937707840860310745400684474893910554276634255829496935186713643726293921107996997614467502208906502984830233935709365441479 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (773655727780173453216772597920504727823039960866146267247517620924811781425694254974663384818220470550756593246057327677751069025577812369372546468456064040519 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanH0) + ((q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanP6) / (13 : Rat))) = N3.frac (773655727780173453216772597920504727823039960866146267247517620924811781425694254974663384818220470550756593246057327677751069025577812369372546468456064040519) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6193690445 : Int) * 1099511627776 - (49549523559 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G023082P08AtanUp - q11EdgeS003G023082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((773655727780173453216772597920504727823039960866146267247517620924811781425694254974663384818220470550756593246057327677751069025577812369372546468456064040519 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (773655727795797804711104139038569621958154758226418000951555801534861862008619240527456311746922602596589370561712261468013709173169529487647384336414046371399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanH0) + ((q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P08AtanUp - q11EdgeS003G023082P08AtanDown)) = N3.frac (773655727795797804711104139038569621958154758226418000951555801534861862008619240527456311746922602596589370561712261468013709173169529487647384336414046371399) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G023082P08AtanSeries.lo = N3.frac (773655727780173444860665397052657585788002498426872308720471952613684988417317266262023291048714801304437340088369164537774368167570514050092415972244674101689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0d0487b6c02656c
  have hBridge52 : q11EdgeS003G023082P08AtanSeries.hi = N3.frac (773655727795797804711104139038569621958154758226418000951555801534861862008619240527456311746922602596589370561712261468013709173169529487647384336414046371399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e6f73c836f39f1b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (773655727780173444860665397052657585788002498426872308720471952613684988417317266262023291048714801304437340088369164537774368167570514050092415972244674101689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (773655727780173444860665397052657585788002498426872308720471952613684988417317266262023291048714801304437340088369164537774368167570514050092415972244674101689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanH0) - ((q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanP6) / (13 : Rat))) = q11EdgeS003G023082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (773655727795797804711104139038569621958154758226418000951555801534861862008619240527456311746922602596589370561712261468013709173169529487647384336414046371399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (773655727795797804711104139038569621958154758226418000951555801534861862008619240527456311746922602596589370561712261468013709173169529487647384336414046371399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanH0) + ((q11EdgeS003G023082P08AtanDown * q11EdgeS003G023082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P08AtanUp - q11EdgeS003G023082P08AtanDown)) = q11EdgeS003G023082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a01883fc870679a7 : q11EdgeS003G023082P08AtanShifted.lo = N3.frac (475137942667175894244147130482667596388606033728783287826406086139485586414630537084753790947790545457391359856537726696642057030896807551818032125321494784618809400178489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7732704ef5f7f128 : q11EdgeS003G023082P08AtanShifted.hi = N3.frac (475137942668665949317389037056427222566740634682738753647054028930317544915046459619568307428342557885009905529417296415756428239480007733019086117984683153606077181588424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanShifted_exact : atanS q11EdgeS003G023082P08AtanReduced = q11EdgeS003G023082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082P08AtanReduced q11EdgeS003G023082P08AtanRatio q11EdgeS003G023082P08AtanIndex q11EdgeS003G023082P08AtanSeries q11EdgeS003G023082P08AtanShifted
    q11EdgeS003G023082P08AtanIndex_exact q11EdgeS003G023082P08AtanRatio_exact q11EdgeS003G023082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G023082P08AtanSeries.lo = N3.frac (773655727780173444860665397052657585788002498426872308720471952613684988417317266262023291048714801304437340088369164537774368167570514050092415972244674101689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0d0487b6c02656c
  have hBridge9 : q11EdgeS003G023082P08AtanSeries.hi = N3.frac (773655727795797804711104139038569621958154758226418000951555801534861862008619240527456311746922602596589370561712261468013709173169529487647384336414046371399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e6f73c836f39f1b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (773655727780173444860665397052657585788002498426872308720471952613684988417317266262023291048714801304437340088369164537774368167570514050092415972244674101689 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (475137942667175894244147130482667596388606033728783287826406086139485586414630537084753790947790545457391359856537726696642057030896807551818032125321494784618809400178489961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G023082P08AtanSeries.lo) = N3.frac (475137942667175894244147130482667596388606033728783287826406086139485586414630537084753790947790545457391359856537726696642057030896807551818032125321494784618809400178489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (773655727795797804711104139038569621958154758226418000951555801534861862008619240527456311746922602596589370561712261468013709173169529487647384336414046371399 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (475137942668665949317389037056427222566740634682738753647054028930317544915046459619568307428342557885009905529417296415756428239480007733019086117984683153606077181588424087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G023082P08AtanSeries.hi) = N3.frac (475137942668665949317389037056427222566740634682738753647054028930317544915046459619568307428342557885009905529417296415756428239480007733019086117984683153606077181588424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G023082P08AtanShifted.lo = N3.frac (475137942667175894244147130482667596388606033728783287826406086139485586414630537084753790947790545457391359856537726696642057030896807551818032125321494784618809400178489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a01883fc870679a7
  have hBridge21 : q11EdgeS003G023082P08AtanShifted.hi = N3.frac (475137942668665949317389037056427222566740634682738753647054028930317544915046459619568307428342557885009905529417296415756428239480007733019086117984683153606077181588424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7732704ef5f7f128
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (475137942667175894244147130482667596388606033728783287826406086139485586414630537084753790947790545457391359856537726696642057030896807551818032125321494784618809400178489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (475137942667175894244147130482667596388606033728783287826406086139485586414630537084753790947790545457391359856537726696642057030896807551818032125321494784618809400178489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G023082P08AtanSeries.lo) = q11EdgeS003G023082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (475137942668665949317389037056427222566740634682738753647054028930317544915046459619568307428342557885009905529417296415756428239480007733019086117984683153606077181588424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (475137942668665949317389037056427222566740634682738753647054028930317544915046459619568307428342557885009905529417296415756428239480007733019086117984683153606077181588424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G023082P08AtanSeries.hi) = q11EdgeS003G023082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G023082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_87a45ca5ad8c11cf : q11EdgeS003G023082P08AtanPositive.lo = N3.frac (2098347943826944820679607477150839272647640789087475308340477340699973249994364835114721242316089370057954186248121936296491262367156891756659110768528088417892247233094466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_707022302adf5d9d : q11EdgeS003G023082P08AtanPositive.hi = N3.frac (2098347943828434875761041043720858993855483397257741841039547430211027978130462694298196333622144080559168115327047081168875727502769311015560730945697354982995469654796813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P08AtanPositive_exact : atanP q11EdgeS003G023082P08AtanMagnitude = q11EdgeS003G023082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082P08AtanMagnitude q11EdgeS003G023082P08AtanReduced q11EdgeS003G023082P08AtanShifted q11EdgeS003G023082P08AtanPositive
    q11EdgeS003G023082P08AtanReduced_exact q11EdgeS003G023082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P08AtanMagnitude = N3.frac (5631191286860848038119) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (1 : Int) * 1680500573050000000000 < (5631191286860848038119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3950690713810848038118 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082P08AtanShifted.lo = N3.frac (475137942667175894244147130482667596388606033728783287826406086139485586414630537084753790947790545457391359856537726696642057030896807551818032125321494784618809400178489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a01883fc870679a7
  have hBridge24 : q11EdgeS003G023082P08AtanShifted.hi = N3.frac (475137942668665949317389037056427222566740634682738753647054028930317544915046459619568307428342557885009905529417296415756428239480007733019086117984683153606077181588424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7732704ef5f7f128
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (475137942668665949317389037056427222566740634682738753647054028930317544915046459619568307428342557885009905529417296415756428239480007733019086117984683153606077181588424087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2098347943826944820679607477150839272647640789087475308340477340699973249994364835114721242316089370057954186248121936296491262367156891756659110768528088417892247233094466153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P08AtanShifted.hi) = N3.frac (2098347943826944820679607477150839272647640789087475308340477340699973249994364835114721242316089370057954186248121936296491262367156891756659110768528088417892247233094466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (475137942667175894244147130482667596388606033728783287826406086139485586414630537084753790947790545457391359856537726696642057030896807551818032125321494784618809400178489961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2098347943828434875761041043720858993855483397257741841039547430211027978130462694298196333622144080559168115327047081168875727502769311015560730945697354982995469654796813719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P08AtanShifted.lo) = N3.frac (2098347943828434875761041043720858993855483397257741841039547430211027978130462694298196333622144080559168115327047081168875727502769311015560730945697354982995469654796813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082P08AtanPositive.lo = N3.frac (2098347943826944820679607477150839272647640789087475308340477340699973249994364835114721242316089370057954186248121936296491262367156891756659110768528088417892247233094466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87a45ca5ad8c11cf
  have hBridge46 : q11EdgeS003G023082P08AtanPositive.hi = N3.frac (2098347943828434875761041043720858993855483397257741841039547430211027978130462694298196333622144080559168115327047081168875727502769311015560730945697354982995469654796813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_707022302adf5d9d
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2098347943826944820679607477150839272647640789087475308340477340699973249994364835114721242316089370057954186248121936296491262367156891756659110768528088417892247233094466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2098347943826944820679607477150839272647640789087475308340477340699973249994364835114721242316089370057954186248121936296491262367156891756659110768528088417892247233094466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P08AtanShifted.hi) = q11EdgeS003G023082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2098347943828434875761041043720858993855483397257741841039547430211027978130462694298196333622144080559168115327047081168875727502769311015560730945697354982995469654796813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2098347943828434875761041043720858993855483397257741841039547430211027978130462694298196333622144080559168115327047081168875727502769311015560730945697354982995469654796813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P08AtanShifted.lo) = q11EdgeS003G023082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082P08AtanValue_exact : atanI q11EdgeS003G023082P08AtanArgument = q11EdgeS003G023082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082P08AtanArgument q11EdgeS003G023082P08AtanMagnitude q11EdgeS003G023082P08AtanPositive q11EdgeS003G023082P08AtanValue
    q11EdgeS003G023082P08AtanMagnitude_exact q11EdgeS003G023082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P08AtanArgument = N3.frac (5631191286860848038119) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (0 : Int) * 1680500573050000000000 ≤ (5631191286860848038119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5631191286860848038119 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P08AtanPositive.lo = N3.frac (2098347943826944820679607477150839272647640789087475308340477340699973249994364835114721242316089370057954186248121936296491262367156891756659110768528088417892247233094466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87a45ca5ad8c11cf
  have hBridge10 : q11EdgeS003G023082P08AtanPositive.hi = N3.frac (2098347943828434875761041043720858993855483397257741841039547430211027978130462694298196333622144080559168115327047081168875727502769311015560730945697354982995469654796813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_707022302adf5d9d
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1408235915803 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2098347943826944820679607477150839272647640789087475308340477340699973249994364835114721242316089370057954186248121936296491262367156891756659110768528088417892247233094466153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1559814805434836982070418381596948057674110312115205531640674802521274380801268102348369042877080469741827795172917592767665471084570878286151969633238814230328577462766665728 rfl
  have hInt13 : (2098347943826944820679607477150839272647640789087475308340477340699973249994364835114721242316089370057954186248121936296491262367156891756659110768528088417892247233094466153 : Int) * 1099511627776 < ((1408235915803 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 78517193817182023871183061665265318010319031929348395495712527210840584299271512370707638332034560912190990232926222772447765816644760937038958425243873769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G023082P08AtanPositive.lo) = N3.frac (1408235915803) 1099511627776 := root129_rdn_cert (1408235915803 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1408235915805 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2098347943828434875761041043720858993855483397257741841039547430211027978130462694298196333622144080559168115327047081168875727502769311015560730945697354982995469654796813719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1559815694245738991136457683991469608488793299800736484318095552331263031352256369899732909370133424661415424859136828979883920179647217906026834451452488579257458715938258943 rfl
  have hInt17 : (2098347943828434875761041043720858993855483397257741841039547430211027978130462694298196333622144080559168115327047081168875727502769311015560730945697354982995469654796813719 : Int) * 1099511627776 ≤ (1408235915805 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78516305006280014805143759270743767195636044243817442818291777400851933748283244819343771838981605992603360546706986560229316721568421317164093607030199420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G023082P08AtanPositive.hi) = N3.frac (1408235915805) 1099511627776 := root129_rup_cert (1408235915805 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082P08AtanValue.lo = N3.frac (1408235915803) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G023082P08AtanValue.hi = N3.frac (1408235915805) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1408235915803 : Int) * 1099511627776 = (1408235915803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082P08AtanPositive.lo) = q11EdgeS003G023082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1408235915805 : Int) * 1099511627776 = (1408235915805 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082P08AtanPositive.hi) = q11EdgeS003G023082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082P08 : EV := ⟨⟨((-4522564715 : Rat) / 8589934592), ((-578888283499 : Rat) / 1099511627776)⟩, ⟨((77091004289 : Rat) / 549755813888), ((38545502149 : Rat) / 274877906944)⟩, ⟨((1408235915803 : Rat) / 1099511627776), ((1408235915805 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G023082P08AtU_exact : edge q11EdgeS003G023082P08U q11EdgeS003G023082Y = q11EdgeS003G023082P08 := by
  refine q11Edge082_exact q11EdgeS003G023082P08U q11EdgeS003G023082Y q11EdgeS003G023082P08LogArgument q11EdgeS003G023082P08AtanArgument q11EdgeS003G023082P08LogValue q11EdgeS003G023082P08AtanValue q11EdgeS003G023082P08
    q11EdgeS003G023082P08LogArgument_exact q11EdgeS003G023082P08AtanArgument_exact q11EdgeS003G023082P08LogValue_exact q11EdgeS003G023082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P08U = N3.frac (5631191286860848038119) (5107705122938974405000) := rfl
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
  have hInt18 : (0 : Int) * 5107705122938974405000 ≤ (5631191286860848038119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5631191286860848038119 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082P08LogValue.lo = N3.frac (77091004289) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G023082P08LogValue.hi = N3.frac (38545502149) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (77091004289 : Int) * (549755813888 : Int) = (77091004289 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.lo) = N3.frac (77091004289) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (38545502149 : Int) * (274877906944 : Int) = (38545502149 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.hi) = N3.frac (38545502149) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082P08AtanValue.lo = N3.frac (1408235915803) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G023082P08AtanValue.hi = N3.frac (1408235915805) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((77091004289 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-472664809599 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.lo) - (1 : Rat)) = N3.frac (-472664809599) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5631191286860848038119 : Int) * (-472664809599 : Int) * (2807990586961222972576775536640000 : Int) = (-2661665957419630528345189829104281 : Int) * 5107705122938974405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2661665957419630528345189829104281) (2807990586961222972576775536640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (1408235915803 : Int) * (8774970584253821789302423552 : Int) = (3697720724213332892045546875 : Int) * 1021541024587794881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082P08AtanValue.lo) = N3.frac (3697720724213332892045546875) (8774970584253821789302423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2661665957419630528345189829104281 : Int) * 8774970584253821789302423552 + (3697720724213332892045546875 : Int) * 2807990586961222972576775536640000) * (2807990586961222972576775536640000 : Int) = (-1478395325671364002890614829104281 : Int) * 2807990586961222972576775536640000 * 8774970584253821789302423552 := rfl
  have hBridge57 : ((q11EdgeS003G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P08AtanValue.lo)) = N3.frac (-1478395325671364002890614829104281) (2807990586961222972576775536640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((38545502149 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-236332404795 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.hi) - (1 : Rat)) = N3.frac (-236332404795) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (280799058696122297257677553664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5631191286860848038119 : Int) * (-236332404795 : Int) * (280799058696122297257677553664000 : Int) = (-266166595736894980676344219676121 : Int) * 5107705122938974405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.hi) - (1 : Rat))) = N3.frac (-266166595736894980676344219676121) (280799058696122297257677553664000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (1408235915805 : Int) * (8774970584253821789302423552 : Int) = (3697720724218584456336328125 : Int) * 1021541024587794881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082P08AtanValue.hi) = N3.frac (3697720724218584456336328125) (8774970584253821789302423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (280799058696122297257677553664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (280799058696122297257677553664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-266166595736894980676344219676121 : Int) * 8774970584253821789302423552 + (3697720724218584456336328125 : Int) * 280799058696122297257677553664000) * (280799058696122297257677553664000 : Int) = (-147839532561900278073581719676121 : Int) * 280799058696122297257677553664000 * 8774970584253821789302423552 := rfl
  have hBridge77 : ((q11EdgeS003G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P08AtanValue.hi)) = N3.frac (-147839532561900278073581719676121) (280799058696122297257677553664000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2807990586961222972576775536640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-578888283520 : Int) * 2807990586961222972576775536640000 ≤ (-1478395325671364002890614829104281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 948584546490541799964405812690944 rfl
  have hInt80 : (-1478395325671364002890614829104281 : Int) * 1099511627776 < ((-578888283520 : Int)+1) * 2807990586961222972576775536640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1859406040470681172612369723949055 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P08AtanValue.lo))) = N3.frac (-578888283520) 1099511627776 := root129_rdn_cert (-578888283520 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (280799058696122297257677553664000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-578888283499 : Int)-1) * 280799058696122297257677553664000 < (-147839532561900278073581719676121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236054541102838133382967516463103 rfl
  have hInt84 : (-147839532561900278073581719676121 : Int) * 1099511627776 ≤ (-578888283499 : Int) * 280799058696122297257677553664000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44744517593284163874710037200896 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P08AtanValue.hi))) = N3.frac (-578888283499) 1099511627776 := root129_rup_cert (-578888283499 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082P08.g.lo = N3.frac (-4522564715) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-578888283520 : Int) * 8589934592 = (-4522564715 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P08AtanValue.lo))) = q11EdgeS003G023082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082P08.g.hi = N3.frac (-578888283499) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-578888283499 : Int) * 1099511627776 = (-578888283499 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P08AtanValue.hi))) = q11EdgeS003G023082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082P08.l.lo = N3.frac (77091004289) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (77091004289 : Int) * 549755813888 = (77091004289 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.lo) = q11EdgeS003G023082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082P08.l.hi = N3.frac (38545502149) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (38545502149 : Int) * 274877906944 = (38545502149 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P08LogValue.hi) = q11EdgeS003G023082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082P08.a.lo = N3.frac (1408235915803) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1408235915803 : Int) * 1099511627776 = (1408235915803 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G023082P08AtanValue.lo = q11EdgeS003G023082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082P08.a.hi = N3.frac (1408235915805) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1408235915805 : Int) * 1099511627776 = (1408235915805 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G023082P08AtanValue.hi = q11EdgeS003G023082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082P08_exact : edge (q11EdgeS003G023082X - pinnedEdge 8) q11EdgeS003G023082Y = q11EdgeS003G023082P08 := by
  rw [q11EdgeS003G023082P08U_exact]
  exact q11EdgeS003G023082P08AtU_exact

end Li2Lean.P0.Q11Data
end
