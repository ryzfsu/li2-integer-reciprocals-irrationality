/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G029.Coordinates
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
def q11EdgeS002G029082P08U : Rat := ((22392128572020384911 : Rat) / 19669665174960445000)
def q11EdgeS002G029082P08LogArgument : Rat := ((515584434075932104633597594728596477921 : Rat) / 386895728095051713413007314598025000000)
def q11EdgeS002G029082P08AtanArgument : Rat := ((22392128572020384911 : Rat) / 3765237321875000000)
theorem q11EdgeS002G029082P08U_exact : q11EdgeS002G029082X - pinnedEdge 8 = q11EdgeS002G029082P08U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 32 - (40 : Int) * 19669665174960445000) * (19669665174960445000 : Int) = (22392128572020384911 : Int) * 19669665174960445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G029082X - pinnedEdge 8) = N3.frac (22392128572020384911) (19669665174960445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082P08U = N3.frac (22392128572020384911) (19669665174960445000) := rfl
  have hInt9 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22392128572020384911 : Int) * 19669665174960445000 = (22392128572020384911 : Int) * 19669665174960445000 := rfl
  have hBridge12 : (q11EdgeS002G029082X - pinnedEdge 8) = q11EdgeS002G029082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082P08LogArgument_exact : q11EdgeS002G029082P08U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082P08LogArgument := by
  have hBridge1 : q11EdgeS002G029082P08U = N3.frac (22392128572020384911) (19669665174960445000) := rfl
  have hInt2 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22392128572020384911 : Int) * (22392128572020384911 : Int) * (386895728095051713413007314598025000000 : Int) = (501407421985891682280081969728596477921 : Int) * 19669665174960445000 * 19669665174960445000 := rfl
  have hBridge6 : (q11EdgeS002G029082P08U * q11EdgeS002G029082P08U) = N3.frac (501407421985891682280081969728596477921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08U ^ 2) = (q11EdgeS002G029082P08U * q11EdgeS002G029082P08U) := pow_two q11EdgeS002G029082P08U
  have hBridge8 : (q11EdgeS002G029082P08U ^ 2) = N3.frac (501407421985891682280081969728596477921) (386895728095051713413007314598025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt10 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (753047464375000 : Int) * (753047464375000 : Int) * (15475829123802068536520292583921 : Int) = (567080483601616894140625000000 : Int) * 3933933034992089 * 3933933034992089 := rfl
  have hBridge14 : (q11EdgeS002G029082Y * q11EdgeS002G029082Y) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G029082Y ^ 2) = (q11EdgeS002G029082Y * q11EdgeS002G029082Y) := pow_two q11EdgeS002G029082Y
  have hBridge16 : (q11EdgeS002G029082Y ^ 2) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := hBridge15.trans hBridge14
  have hInt17 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((501407421985891682280081969728596477921 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 386895728095051713413007314598025000000) * (386895728095051713413007314598025000000 : Int) = (515584434075932104633597594728596477921 : Int) * 386895728095051713413007314598025000000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082P08U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (515584434075932104633597594728596477921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082P08LogArgument = N3.frac (515584434075932104633597594728596477921) (386895728095051713413007314598025000000) := rfl
  have hInt23 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (515584434075932104633597594728596477921 : Int) * 386895728095051713413007314598025000000 = (515584434075932104633597594728596477921 : Int) * 386895728095051713413007314598025000000 := rfl
  have hBridge26 : ((q11EdgeS002G029082P08U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082P08AtanArgument_exact : q11EdgeS002G029082P08U / q11EdgeS002G029082Y = q11EdgeS002G029082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G029082P08U = N3.frac (22392128572020384911) (19669665174960445000) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22392128572020384911 : Int) * 3933933034992089 * (3765237321875000000 : Int) = (22392128572020384911 : Int) * 19669665174960445000 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082P08U / q11EdgeS002G029082Y) = N3.frac (22392128572020384911) (3765237321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082P08AtanArgument = N3.frac (22392128572020384911) (3765237321875000000) := rfl
  have hInt10 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22392128572020384911 : Int) * 3765237321875000000 = (22392128572020384911 : Int) * 3765237321875000000 := rfl
  have hBridge13 : (q11EdgeS002G029082P08U / q11EdgeS002G029082Y) = q11EdgeS002G029082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082P08LogK : Int := 0
def q11EdgeS002G029082P08LogDown : Rat := ((1465229619251 : Rat) / 1099511627776)
def q11EdgeS002G029082P08LogUp : Rat := ((366307404813 : Rat) / 274877906944)
def q11EdgeS002G029082P08LogY : Rat := ((365717991475 : Rat) / 2564741247027)
theorem q11EdgeS002G029082P08LogK_exact : logRed q11EdgeS002G029082P08LogArgument = q11EdgeS002G029082P08LogK := by
  have hBridge1 : q11EdgeS002G029082P08LogArgument = N3.frac (515584434075932104633597594728596477921) (386895728095051713413007314598025000000) := rfl
  have hInt2 : (386895728095051713413007314598025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (89553896127861248822003773578421720481 : Int) * 515584434075932104633597594728596477921 + (-119341185496456464500883163669968344070 : Int) * 386895728095051713413007314598025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082P08LogArgument.num = (515584434075932104633597594728596477921 : Int) ∧ q11EdgeS002G029082P08LogArgument.den = (386895728095051713413007314598025000000 : Nat) := N3.canonical hInt2 (89553896127861248822003773578421720481) (-119341185496456464500883163669968344070) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 515584434075932104633597594728596477921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (515584434075932104633597594728596477921 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 515584434075932104633597594728596477921 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 386895728095051713413007314598025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (386895728095051713413007314598025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 386895728095051713413007314598025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (515584434075932104633597594728596477921 : Int) * 1 * (386895728095051713413007314598025000000 : Int) = (515584434075932104633597594728596477921 : Int) * 386895728095051713413007314598025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082P08LogArgument / pow2z (0 : Int)) = N3.frac (515584434075932104633597594728596477921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (515584434075932104633597594728596477921 : Int) * 3 ≤ (4 : Int) * 386895728095051713413007314598025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 829610152410539751236474206310566237 rfl
  have hBridge42 : (q11EdgeS002G029082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt45 : (2 : Int) * 386895728095051713413007314598025000000 ≤ (515584434075932104633597594728596477921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 772961846037692887074778154989739433763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G029082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 128 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G029082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 515584434075932104633597594728596477921 : Int) - (Nat.log2 386895728095051713413007314598025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G029082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G029082P08LogDown_exact : rdn (q11EdgeS002G029082P08LogArgument / pow2z q11EdgeS002G029082P08LogK) = q11EdgeS002G029082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G029082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P08LogArgument = N3.frac (515584434075932104633597594728596477921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (515584434075932104633597594728596477921 : Int) * 1 * (386895728095051713413007314598025000000 : Int) = (515584434075932104633597594728596477921 : Int) * 386895728095051713413007314598025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P08LogArgument / pow2z q11EdgeS002G029082P08LogK) = N3.frac (515584434075932104633597594728596477921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (386895728095051713413007314598025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465229619251 : Int) * 386895728095051713413007314598025000000 ≤ (515584434075932104633597594728596477921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244825168848566159655325508199879333696 rfl
  have hInt18 : (515584434075932104633597594728596477921 : Int) * 1099511627776 < ((1465229619251 : Int)+1) * 386895728095051713413007314598025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142070559246485553757681806398145666303 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082P08LogArgument / pow2z q11EdgeS002G029082P08LogK)) = N3.frac (1465229619251) 1099511627776 := root129_rdn_cert (1465229619251 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P08LogDown = N3.frac (1465229619251) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465229619251 : Int) * 1099511627776 = (1465229619251 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082P08LogArgument / pow2z q11EdgeS002G029082P08LogK)) = q11EdgeS002G029082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P08LogUp_exact : rup (q11EdgeS002G029082P08LogArgument / pow2z q11EdgeS002G029082P08LogK) = q11EdgeS002G029082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G029082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P08LogArgument = N3.frac (515584434075932104633597594728596477921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (515584434075932104633597594728596477921 : Int) * 1 * (386895728095051713413007314598025000000 : Int) = (515584434075932104633597594728596477921 : Int) * 386895728095051713413007314598025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P08LogArgument / pow2z q11EdgeS002G029082P08LogK) = N3.frac (515584434075932104633597594728596477921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (386895728095051713413007314598025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465229619252 : Int)-1) * 386895728095051713413007314598025000000 < (515584434075932104633597594728596477921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244825168848566159655325508199879333695 rfl
  have hInt18 : (515584434075932104633597594728596477921 : Int) * 1099511627776 ≤ (1465229619252 : Int) * 386895728095051713413007314598025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142070559246485553757681806398145666304 rfl
  have hBridge19 : (rup (q11EdgeS002G029082P08LogArgument / pow2z q11EdgeS002G029082P08LogK)) = N3.frac (1465229619252) 1099511627776 := root129_rup_cert (1465229619252 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P08LogUp = N3.frac (366307404813) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465229619252 : Int) * 274877906944 = (366307404813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082P08LogArgument / pow2z q11EdgeS002G029082P08LogK)) = q11EdgeS002G029082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P08LogY_exact : logCoordinate q11EdgeS002G029082P08LogDown = q11EdgeS002G029082P08LogY := by
  have hBridge1 : q11EdgeS002G029082P08LogDown = N3.frac (1465229619251) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1465229619251 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (365717991475 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082P08LogDown - (1 : Rat)) = N3.frac (365717991475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1465229619251 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2564741247027 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082P08LogDown + (1 : Rat)) = N3.frac (2564741247027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (365717991475 : Int) * 1099511627776 * (2564741247027 : Int) = (365717991475 : Int) * 1099511627776 * (2564741247027 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082P08LogDown - (1 : Rat)) / (q11EdgeS002G029082P08LogDown + (1 : Rat))) = N3.frac (365717991475) (2564741247027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082P08LogDown = ((q11EdgeS002G029082P08LogDown - (1 : Rat)) / (q11EdgeS002G029082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082P08LogDown = N3.frac (365717991475) (2564741247027) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt23 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (365717991475 : Int) * 2564741247027 = (365717991475 : Int) * 2564741247027 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082P08LogDown = q11EdgeS002G029082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082P08LogH0 : Rat := ((318254701533296707601775101904858887420828998623224351015683859402002393858738726359652584181094399070331331188355908989564116 : Rat) / 316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991)
def q11EdgeS002G029082P08LogH1 : Rat := ((16215868071290636745951003063146466154768871483572495612836790736105929872302825844314445372869505893 : Rat) / 48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679)
def q11EdgeS002G029082P08LogH2 : Rat := ((7412982198021248629068737730716281825728569331321753427826603223208518374176 : Rat) / 36525890493770630849008271965603000343764955862719797228002926548585656292755)
def q11EdgeS002G029082P08LogH3 : Rat := ((161202814124141458646311534791783587797748295599117 : Rat) / 1110564267138197934266792696149879999837091450276319)
def q11EdgeS002G029082P08LogH4 : Rat := ((2724467449993122035326172 : Rat) / 24118958102072573799908673)
def q11EdgeS002G029082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P08LogP1 : Rat := ((133749649288508172675625 : Rat) / 6577897664201611036338729)
def q11EdgeS002G029082P08LogP2 : Rat := ((17888968684798934741229434911878251871469140625 : Rat) / 43268737680709010425978936213631688305341225335441)
def q11EdgeS002G029082P08LogP3 : Rat := ((2392643287724962823516162065338739702104703169256275261791025634765625 : Rat) / 284617328522888032589674846485218184496869785943271147231191635443524594489)
def q11EdgeS002G029082P08LogP4 : Rat := ((320015200605716928989464306315956038823599957769752882511157444036825766654556811676025390625 : Rat) / 1872183660482007754668637992250310755426374548205967842608216865665267403582517998164556822970664481)
def q11EdgeS002G029082P08LogP5 : Rat := ((42801920848006227400877729509229257715058220416194923858228869216876684394060528559612647513964928188419342041015625 : Rat) / 12315032527241020811470931685195157168450922665833500769014366930335151085719076452507826540860700568657938815710842524984649)
def q11EdgeS002G029082P08LogP6 : Rat := ((5724741902295319235546592898754107803855785267192066271205523866132655061093416908206307826778314313933953743171473996262609958648681640625 : Rat) / 81007023695505573631112245016366846681852337419939524747768594290713340161535053890742482345512647574671273100611397961749395287961864946631889171121)
theorem q11EdgeS002G029082P08LogH6_exact : hsum (q11EdgeS002G029082P08LogY ^ 2) 6 0 = q11EdgeS002G029082P08LogH6 := by
  have hBridge1 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt2 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge6 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge8 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082P08LogH5_exact : hsum (q11EdgeS002G029082P08LogY ^ 2) 5 1 = q11EdgeS002G029082P08LogH5 := by
  have hBridge1 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt2 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge6 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge8 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133749649288508172675625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6577897664201611036338729 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH6)) = q11EdgeS002G029082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P08LogY ^ 2) 5 0 q11EdgeS002G029082P08LogH6 q11EdgeS002G029082P08LogH5 q11EdgeS002G029082P08LogH6_exact hBridge32
theorem q11EdgeS002G029082P08LogH4_exact : hsum (q11EdgeS002G029082P08LogY ^ 2) 4 2 = q11EdgeS002G029082P08LogH4 := by
  have hBridge1 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt2 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge6 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge8 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P08LogH4 = N3.frac (2724467449993122035326172) (24118958102072573799908673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72356874306217721399726019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133749649288508172675625 : Int) * (1 : Int) * (72356874306217721399726019 : Int) = (133749649288508172675625 : Int) * 6577897664201611036338729 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH5) = N3.frac (133749649288508172675625) (72356874306217721399726019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72356874306217721399726019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24118958102072573799908673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72356874306217721399726019 + (133749649288508172675625 : Int) * 9) * (24118958102072573799908673 : Int) = (2724467449993122035326172 : Int) * 9 * 72356874306217721399726019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH5)) = N3.frac (2724467449993122035326172) (24118958102072573799908673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24118958102072573799908673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24118958102072573799908673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2724467449993122035326172 : Int) * 24118958102072573799908673 = (2724467449993122035326172 : Int) * 24118958102072573799908673 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH5)) = q11EdgeS002G029082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P08LogY ^ 2) 4 1 q11EdgeS002G029082P08LogH5 q11EdgeS002G029082P08LogH4 q11EdgeS002G029082P08LogH5_exact hBridge32
theorem q11EdgeS002G029082P08LogH3_exact : hsum (q11EdgeS002G029082P08LogY ^ 2) 3 3 = q11EdgeS002G029082P08LogH3 := by
  have hBridge1 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt2 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge6 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge8 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P08LogH3 = N3.frac (161202814124141458646311534791783587797748295599117) (1110564267138197934266792696149879999837091450276319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P08LogH4 = N3.frac (2724467449993122035326172) (24118958102072573799908673) := rfl
  have hInt19 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24118958102072573799908673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158652038162599704895256099449982857119584492896617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133749649288508172675625 : Int) * (2724467449993122035326172 : Int) * (158652038162599704895256099449982857119584492896617 : Int) = (364396565934536250150776477400104382594828957500 : Int) * 6577897664201611036338729 * 24118958102072573799908673 := rfl
  have hBridge23 : ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH4) = N3.frac (364396565934536250150776477400104382594828957500) (158652038162599704895256099449982857119584492896617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158652038162599704895256099449982857119584492896617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1110564267138197934266792696149879999837091450276319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158652038162599704895256099449982857119584492896617 + (364396565934536250150776477400104382594828957500 : Int) * 7) * (1110564267138197934266792696149879999837091450276319 : Int) = (161202814124141458646311534791783587797748295599117 : Int) * 7 * 158652038162599704895256099449982857119584492896617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH4)) = N3.frac (161202814124141458646311534791783587797748295599117) (1110564267138197934266792696149879999837091450276319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1110564267138197934266792696149879999837091450276319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1110564267138197934266792696149879999837091450276319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161202814124141458646311534791783587797748295599117 : Int) * 1110564267138197934266792696149879999837091450276319 = (161202814124141458646311534791783587797748295599117 : Int) * 1110564267138197934266792696149879999837091450276319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH4)) = q11EdgeS002G029082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P08LogY ^ 2) 3 2 q11EdgeS002G029082P08LogH4 q11EdgeS002G029082P08LogH3 q11EdgeS002G029082P08LogH4_exact hBridge32
theorem q11EdgeS002G029082P08LogH2_exact : hsum (q11EdgeS002G029082P08LogY ^ 2) 2 4 = q11EdgeS002G029082P08LogH2 := by
  have hBridge1 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt2 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge6 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge8 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P08LogH2 = N3.frac (7412982198021248629068737730716281825728569331321753427826603223208518374176) (36525890493770630849008271965603000343764955862719797228002926548585656292755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P08LogH3 = N3.frac (161202814124141458646311534791783587797748295599117) (1110564267138197934266792696149879999837091450276319) := rfl
  have hInt19 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1110564267138197934266792696149879999837091450276319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7305178098754126169801654393120600068752991172543959445600585309717131258551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133749649288508172675625 : Int) * (161202814124141458646311534791783587797748295599117 : Int) * (7305178098754126169801654393120600068752991172543959445600585309717131258551 : Int) = (21560819853424491853416667519136351395115631755558796445203582698277423125 : Int) * 6577897664201611036338729 * 1110564267138197934266792696149879999837091450276319 := rfl
  have hBridge23 : ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH3) = N3.frac (21560819853424491853416667519136351395115631755558796445203582698277423125) (7305178098754126169801654393120600068752991172543959445600585309717131258551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7305178098754126169801654393120600068752991172543959445600585309717131258551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36525890493770630849008271965603000343764955862719797228002926548585656292755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7305178098754126169801654393120600068752991172543959445600585309717131258551 + (21560819853424491853416667519136351395115631755558796445203582698277423125 : Int) * 5) * (36525890493770630849008271965603000343764955862719797228002926548585656292755 : Int) = (7412982198021248629068737730716281825728569331321753427826603223208518374176 : Int) * 5 * 7305178098754126169801654393120600068752991172543959445600585309717131258551 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH3)) = N3.frac (7412982198021248629068737730716281825728569331321753427826603223208518374176) (36525890493770630849008271965603000343764955862719797228002926548585656292755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36525890493770630849008271965603000343764955862719797228002926548585656292755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36525890493770630849008271965603000343764955862719797228002926548585656292755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7412982198021248629068737730716281825728569331321753427826603223208518374176 : Int) * 36525890493770630849008271965603000343764955862719797228002926548585656292755 = (7412982198021248629068737730716281825728569331321753427826603223208518374176 : Int) * 36525890493770630849008271965603000343764955862719797228002926548585656292755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH3)) = q11EdgeS002G029082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P08LogY ^ 2) 2 3 q11EdgeS002G029082P08LogH3 q11EdgeS002G029082P08LogH2 q11EdgeS002G029082P08LogH3_exact hBridge32
theorem q11EdgeS002G029082P08LogH1_exact : hsum (q11EdgeS002G029082P08LogY ^ 2) 1 5 = q11EdgeS002G029082P08LogH1 := by
  have hBridge1 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt2 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge6 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge8 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P08LogH1 = N3.frac (16215868071290636745951003063146466154768871483572495612836790736105929872302825844314445372869505893) (48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P08LogH2 = N3.frac (7412982198021248629068737730716281825728569331321753427826603223208518374176) (36525890493770630849008271965603000343764955862719797228002926548585656292755) := rfl
  have hInt19 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36525890493770630849008271965603000343764955862719797228002926548585656292755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133749649288508172675625 : Int) * (7412982198021248629068737730716281825728569331321753427826603223208518374176 : Int) * (48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679 : Int) = (198296753833459289341544685004918580565444793365881848299824218747530974985727415573236998564932000 : Int) * 6577897664201611036338729 * 36525890493770630849008271965603000343764955862719797228002926548585656292755 := rfl
  have hBridge23 : ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH2) = N3.frac (198296753833459289341544685004918580565444793365881848299824218747530974985727415573236998564932000) (48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679 + (198296753833459289341544685004918580565444793365881848299824218747530974985727415573236998564932000 : Int) * 3) * (48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679 : Int) = (16215868071290636745951003063146466154768871483572495612836790736105929872302825844314445372869505893 : Int) * 3 * 48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH2)) = N3.frac (16215868071290636745951003063146466154768871483572495612836790736105929872302825844314445372869505893) (48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16215868071290636745951003063146466154768871483572495612836790736105929872302825844314445372869505893 : Int) * 48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679 = (16215868071290636745951003063146466154768871483572495612836790736105929872302825844314445372869505893 : Int) * 48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH2)) = q11EdgeS002G029082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P08LogY ^ 2) 1 4 q11EdgeS002G029082P08LogH2 q11EdgeS002G029082P08LogH1 q11EdgeS002G029082P08LogH2_exact hBridge32
theorem q11EdgeS002G029082P08LogH0_exact : hsum (q11EdgeS002G029082P08LogY ^ 2) 0 6 = q11EdgeS002G029082P08LogH0 := by
  have hBridge1 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt2 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge6 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge8 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P08LogH0 = N3.frac (318254701533296707601775101904858887420828998623224351015683859402002393858738726359652584181094399070331331188355908989564116) (316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P08LogH1 = N3.frac (16215868071290636745951003063146466154768871483572495612836790736105929872302825844314445372869505893) (48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679) := rfl
  have hInt19 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133749649288508172675625 : Int) * (16215868071290636745951003063146466154768871483572495612836790736105929872302825844314445372869505893 : Int) * (316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991 : Int) = (2168866667443840107354521984849853430588650200164497944315108190066849325282430745285036299003084474777568251777617514958125 : Int) * 6577897664201611036338729 * 48052713952371532369828375134424642722610280070619841293610899552075196691951295286223625122913721679 := rfl
  have hBridge23 : ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH1) = N3.frac (2168866667443840107354521984849853430588650200164497944315108190066849325282430745285036299003084474777568251777617514958125) (316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991 + (2168866667443840107354521984849853430588650200164497944315108190066849325282430745285036299003084474777568251777617514958125 : Int) * 1) * (316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991 : Int) = (318254701533296707601775101904858887420828998623224351015683859402002393858738726359652584181094399070331331188355908989564116 : Int) * 1 * 316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH1)) = N3.frac (318254701533296707601775101904858887420828998623224351015683859402002393858738726359652584181094399070331331188355908989564116) (316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (318254701533296707601775101904858887420828998623224351015683859402002393858738726359652584181094399070331331188355908989564116 : Int) * 316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991 = (318254701533296707601775101904858887420828998623224351015683859402002393858738726359652584181094399070331331188355908989564116 : Int) * 316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P08LogY ^ 2) * q11EdgeS002G029082P08LogH1)) = q11EdgeS002G029082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P08LogY ^ 2) 0 5 q11EdgeS002G029082P08LogH1 q11EdgeS002G029082P08LogH0 q11EdgeS002G029082P08LogH1_exact hBridge32
theorem q11EdgeS002G029082P08LogP0_exact : (q11EdgeS002G029082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P08LogP0 := by
  have hBridge1 : q11EdgeS002G029082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082P08LogP1_exact : (q11EdgeS002G029082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P08LogP1 := by
  have hBridge1 : q11EdgeS002G029082P08LogP1 = N3.frac (133749649288508172675625) (6577897664201611036338729) := rfl
  have hBridge2 : q11EdgeS002G029082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt4 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge8 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge10 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133749649288508172675625 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 1 * 6577897664201611036338729 := rfl
  have hBridge15 : (q11EdgeS002G029082P08LogP0 * (q11EdgeS002G029082P08LogY ^ 2)) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133749649288508172675625 : Int) * 6577897664201611036338729 = (133749649288508172675625 : Int) * 6577897664201611036338729 := rfl
  have hBridge19 : (q11EdgeS002G029082P08LogP0 * (q11EdgeS002G029082P08LogY ^ 2)) = q11EdgeS002G029082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P08LogY ^ 2) 0 q11EdgeS002G029082P08LogP0 q11EdgeS002G029082P08LogP1 q11EdgeS002G029082P08LogP0_exact hBridge19
theorem q11EdgeS002G029082P08LogP2_exact : (q11EdgeS002G029082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P08LogP2 := by
  have hBridge1 : q11EdgeS002G029082P08LogP2 = N3.frac (17888968684798934741229434911878251871469140625) (43268737680709010425978936213631688305341225335441) := rfl
  have hBridge2 : q11EdgeS002G029082P08LogP1 = N3.frac (133749649288508172675625) (6577897664201611036338729) := rfl
  have hBridge3 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt4 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge8 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge10 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge9.trans hBridge8
  have hInt11 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43268737680709010425978936213631688305341225335441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133749649288508172675625 : Int) * (133749649288508172675625 : Int) * (43268737680709010425978936213631688305341225335441 : Int) = (17888968684798934741229434911878251871469140625 : Int) * 6577897664201611036338729 * 6577897664201611036338729 := rfl
  have hBridge15 : (q11EdgeS002G029082P08LogP1 * (q11EdgeS002G029082P08LogY ^ 2)) = N3.frac (17888968684798934741229434911878251871469140625) (43268737680709010425978936213631688305341225335441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43268737680709010425978936213631688305341225335441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43268737680709010425978936213631688305341225335441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17888968684798934741229434911878251871469140625 : Int) * 43268737680709010425978936213631688305341225335441 = (17888968684798934741229434911878251871469140625 : Int) * 43268737680709010425978936213631688305341225335441 := rfl
  have hBridge19 : (q11EdgeS002G029082P08LogP1 * (q11EdgeS002G029082P08LogY ^ 2)) = q11EdgeS002G029082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P08LogY ^ 2) 1 q11EdgeS002G029082P08LogP1 q11EdgeS002G029082P08LogP2 q11EdgeS002G029082P08LogP1_exact hBridge19
theorem q11EdgeS002G029082P08LogP3_exact : (q11EdgeS002G029082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P08LogP3 := by
  have hBridge1 : q11EdgeS002G029082P08LogP3 = N3.frac (2392643287724962823516162065338739702104703169256275261791025634765625) (284617328522888032589674846485218184496869785943271147231191635443524594489) := rfl
  have hBridge2 : q11EdgeS002G029082P08LogP2 = N3.frac (17888968684798934741229434911878251871469140625) (43268737680709010425978936213631688305341225335441) := rfl
  have hBridge3 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt4 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge8 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge10 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge9.trans hBridge8
  have hInt11 : (43268737680709010425978936213631688305341225335441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (284617328522888032589674846485218184496869785943271147231191635443524594489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17888968684798934741229434911878251871469140625 : Int) * (133749649288508172675625 : Int) * (284617328522888032589674846485218184496869785943271147231191635443524594489 : Int) = (2392643287724962823516162065338739702104703169256275261791025634765625 : Int) * 43268737680709010425978936213631688305341225335441 * 6577897664201611036338729 := rfl
  have hBridge15 : (q11EdgeS002G029082P08LogP2 * (q11EdgeS002G029082P08LogY ^ 2)) = N3.frac (2392643287724962823516162065338739702104703169256275261791025634765625) (284617328522888032589674846485218184496869785943271147231191635443524594489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (284617328522888032589674846485218184496869785943271147231191635443524594489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (284617328522888032589674846485218184496869785943271147231191635443524594489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2392643287724962823516162065338739702104703169256275261791025634765625 : Int) * 284617328522888032589674846485218184496869785943271147231191635443524594489 = (2392643287724962823516162065338739702104703169256275261791025634765625 : Int) * 284617328522888032589674846485218184496869785943271147231191635443524594489 := rfl
  have hBridge19 : (q11EdgeS002G029082P08LogP2 * (q11EdgeS002G029082P08LogY ^ 2)) = q11EdgeS002G029082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P08LogY ^ 2) 2 q11EdgeS002G029082P08LogP2 q11EdgeS002G029082P08LogP3 q11EdgeS002G029082P08LogP2_exact hBridge19
theorem q11EdgeS002G029082P08LogP4_exact : (q11EdgeS002G029082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P08LogP4 := by
  have hBridge1 : q11EdgeS002G029082P08LogP4 = N3.frac (320015200605716928989464306315956038823599957769752882511157444036825766654556811676025390625) (1872183660482007754668637992250310755426374548205967842608216865665267403582517998164556822970664481) := rfl
  have hBridge2 : q11EdgeS002G029082P08LogP3 = N3.frac (2392643287724962823516162065338739702104703169256275261791025634765625) (284617328522888032589674846485218184496869785943271147231191635443524594489) := rfl
  have hBridge3 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt4 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge8 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge10 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge9.trans hBridge8
  have hInt11 : (284617328522888032589674846485218184496869785943271147231191635443524594489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1872183660482007754668637992250310755426374548205967842608216865665267403582517998164556822970664481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2392643287724962823516162065338739702104703169256275261791025634765625 : Int) * (133749649288508172675625 : Int) * (1872183660482007754668637992250310755426374548205967842608216865665267403582517998164556822970664481 : Int) = (320015200605716928989464306315956038823599957769752882511157444036825766654556811676025390625 : Int) * 284617328522888032589674846485218184496869785943271147231191635443524594489 * 6577897664201611036338729 := rfl
  have hBridge15 : (q11EdgeS002G029082P08LogP3 * (q11EdgeS002G029082P08LogY ^ 2)) = N3.frac (320015200605716928989464306315956038823599957769752882511157444036825766654556811676025390625) (1872183660482007754668637992250310755426374548205967842608216865665267403582517998164556822970664481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1872183660482007754668637992250310755426374548205967842608216865665267403582517998164556822970664481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1872183660482007754668637992250310755426374548205967842608216865665267403582517998164556822970664481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (320015200605716928989464306315956038823599957769752882511157444036825766654556811676025390625 : Int) * 1872183660482007754668637992250310755426374548205967842608216865665267403582517998164556822970664481 = (320015200605716928989464306315956038823599957769752882511157444036825766654556811676025390625 : Int) * 1872183660482007754668637992250310755426374548205967842608216865665267403582517998164556822970664481 := rfl
  have hBridge19 : (q11EdgeS002G029082P08LogP3 * (q11EdgeS002G029082P08LogY ^ 2)) = q11EdgeS002G029082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P08LogY ^ 2) 3 q11EdgeS002G029082P08LogP3 q11EdgeS002G029082P08LogP4 q11EdgeS002G029082P08LogP3_exact hBridge19
theorem q11EdgeS002G029082P08LogP5_exact : (q11EdgeS002G029082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P08LogP5 := by
  have hBridge1 : q11EdgeS002G029082P08LogP5 = N3.frac (42801920848006227400877729509229257715058220416194923858228869216876684394060528559612647513964928188419342041015625) (12315032527241020811470931685195157168450922665833500769014366930335151085719076452507826540860700568657938815710842524984649) := rfl
  have hBridge2 : q11EdgeS002G029082P08LogP4 = N3.frac (320015200605716928989464306315956038823599957769752882511157444036825766654556811676025390625) (1872183660482007754668637992250310755426374548205967842608216865665267403582517998164556822970664481) := rfl
  have hBridge3 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt4 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge8 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge10 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge9.trans hBridge8
  have hInt11 : (1872183660482007754668637992250310755426374548205967842608216865665267403582517998164556822970664481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12315032527241020811470931685195157168450922665833500769014366930335151085719076452507826540860700568657938815710842524984649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (320015200605716928989464306315956038823599957769752882511157444036825766654556811676025390625 : Int) * (133749649288508172675625 : Int) * (12315032527241020811470931685195157168450922665833500769014366930335151085719076452507826540860700568657938815710842524984649 : Int) = (42801920848006227400877729509229257715058220416194923858228869216876684394060528559612647513964928188419342041015625 : Int) * 1872183660482007754668637992250310755426374548205967842608216865665267403582517998164556822970664481 * 6577897664201611036338729 := rfl
  have hBridge15 : (q11EdgeS002G029082P08LogP4 * (q11EdgeS002G029082P08LogY ^ 2)) = N3.frac (42801920848006227400877729509229257715058220416194923858228869216876684394060528559612647513964928188419342041015625) (12315032527241020811470931685195157168450922665833500769014366930335151085719076452507826540860700568657938815710842524984649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12315032527241020811470931685195157168450922665833500769014366930335151085719076452507826540860700568657938815710842524984649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12315032527241020811470931685195157168450922665833500769014366930335151085719076452507826540860700568657938815710842524984649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42801920848006227400877729509229257715058220416194923858228869216876684394060528559612647513964928188419342041015625 : Int) * 12315032527241020811470931685195157168450922665833500769014366930335151085719076452507826540860700568657938815710842524984649 = (42801920848006227400877729509229257715058220416194923858228869216876684394060528559612647513964928188419342041015625 : Int) * 12315032527241020811470931685195157168450922665833500769014366930335151085719076452507826540860700568657938815710842524984649 := rfl
  have hBridge19 : (q11EdgeS002G029082P08LogP4 * (q11EdgeS002G029082P08LogY ^ 2)) = q11EdgeS002G029082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P08LogY ^ 2) 4 q11EdgeS002G029082P08LogP4 q11EdgeS002G029082P08LogP5 q11EdgeS002G029082P08LogP4_exact hBridge19
theorem q11EdgeS002G029082P08LogP6_exact : (q11EdgeS002G029082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P08LogP6 := by
  have hBridge1 : q11EdgeS002G029082P08LogP6 = N3.frac (5724741902295319235546592898754107803855785267192066271205523866132655061093416908206307826778314313933953743171473996262609958648681640625) (81007023695505573631112245016366846681852337419939524747768594290713340161535053890742482345512647574671273100611397961749395287961864946631889171121) := rfl
  have hBridge2 : q11EdgeS002G029082P08LogP5 = N3.frac (42801920848006227400877729509229257715058220416194923858228869216876684394060528559612647513964928188419342041015625) (12315032527241020811470931685195157168450922665833500769014366930335151085719076452507826540860700568657938815710842524984649) := rfl
  have hBridge3 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hInt4 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge8 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge10 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge9.trans hBridge8
  have hInt11 : (12315032527241020811470931685195157168450922665833500769014366930335151085719076452507826540860700568657938815710842524984649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81007023695505573631112245016366846681852337419939524747768594290713340161535053890742482345512647574671273100611397961749395287961864946631889171121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42801920848006227400877729509229257715058220416194923858228869216876684394060528559612647513964928188419342041015625 : Int) * (133749649288508172675625 : Int) * (81007023695505573631112245016366846681852337419939524747768594290713340161535053890742482345512647574671273100611397961749395287961864946631889171121 : Int) = (5724741902295319235546592898754107803855785267192066271205523866132655061093416908206307826778314313933953743171473996262609958648681640625 : Int) * 12315032527241020811470931685195157168450922665833500769014366930335151085719076452507826540860700568657938815710842524984649 * 6577897664201611036338729 := rfl
  have hBridge15 : (q11EdgeS002G029082P08LogP5 * (q11EdgeS002G029082P08LogY ^ 2)) = N3.frac (5724741902295319235546592898754107803855785267192066271205523866132655061093416908206307826778314313933953743171473996262609958648681640625) (81007023695505573631112245016366846681852337419939524747768594290713340161535053890742482345512647574671273100611397961749395287961864946631889171121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81007023695505573631112245016366846681852337419939524747768594290713340161535053890742482345512647574671273100611397961749395287961864946631889171121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81007023695505573631112245016366846681852337419939524747768594290713340161535053890742482345512647574671273100611397961749395287961864946631889171121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5724741902295319235546592898754107803855785267192066271205523866132655061093416908206307826778314313933953743171473996262609958648681640625 : Int) * 81007023695505573631112245016366846681852337419939524747768594290713340161535053890742482345512647574671273100611397961749395287961864946631889171121 = (5724741902295319235546592898754107803855785267192066271205523866132655061093416908206307826778314313933953743171473996262609958648681640625 : Int) * 81007023695505573631112245016366846681852337419939524747768594290713340161535053890742482345512647574671273100611397961749395287961864946631889171121 := rfl
  have hBridge19 : (q11EdgeS002G029082P08LogP5 * (q11EdgeS002G029082P08LogY ^ 2)) = q11EdgeS002G029082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P08LogY ^ 2) 5 q11EdgeS002G029082P08LogP5 q11EdgeS002G029082P08LogP6 q11EdgeS002G029082P08LogP5_exact hBridge19
def q11EdgeS002G029082P08LogPositive : QI := ⟨((315720212361 : Rat) / 1099511627776), ((39465026551 : Rat) / 137438953472)⟩
theorem q11EdgeS002G029082P08LogPositive_exact : logPos q11EdgeS002G029082P08LogArgument q11EdgeS002G029082P08LogK = q11EdgeS002G029082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082P08LogArgument q11EdgeS002G029082P08LogK q11EdgeS002G029082P08LogDown q11EdgeS002G029082P08LogUp q11EdgeS002G029082P08LogY q11EdgeS002G029082P08LogH0 q11EdgeS002G029082P08LogP6 q11EdgeS002G029082P08LogPositive
    q11EdgeS002G029082P08LogDown_exact q11EdgeS002G029082P08LogUp_exact q11EdgeS002G029082P08LogY_exact q11EdgeS002G029082P08LogH0_exact q11EdgeS002G029082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P08LogDown = N3.frac (1465229619251) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082P08LogUp = N3.frac (366307404813) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G029082P08LogY = N3.frac (365717991475) (2564741247027) := rfl
  have hBridge7 : q11EdgeS002G029082P08LogH0 = N3.frac (318254701533296707601775101904858887420828998623224351015683859402002393858738726359652584181094399070331331188355908989564116) (316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991) := rfl
  have hBridge8 : q11EdgeS002G029082P08LogP6 = N3.frac (5724741902295319235546592898754107803855785267192066271205523866132655061093416908206307826778314313933953743171473996262609958648681640625) (81007023695505573631112245016366846681852337419939524747768594290713340161535053890742482345512647574671273100611397961749395287961864946631889171121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1465229619251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465229619250 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2564741247027 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2564741247026 rfl
  have hInt15 : (0 : Int) * 2564741247027 ≤ (365717991475 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365717991475 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G029082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365717991475 : Int) * (318254701533296707601775101904858887420828998623224351015683859402002393858738726359652584181094399070331331188355908989564116 : Int) * (810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757 : Int) = (116391470222232874739351554413308438850848724455921149941766277284076610075159801881051781565503201295373681704968547943111285239253911100 : Int) * 2564741247027 * 316085834865852867494420579920009033990240348423059853071368751211935544533456295614367547882091314595553762936578291474605991 := rfl
  have hBridge21 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogH0) = N3.frac (116391470222232874739351554413308438850848724455921149941766277284076610075159801881051781565503201295373681704968547943111285239253911100) (810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (116391470222232874739351554413308438850848724455921149941766277284076610075159801881051781565503201295373681704968547943111285239253911100 : Int) * (810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757 : Int) = (232782940444465749478703108826616877701697448911842299883532554568153220150319603762103563131006402590747363409937095886222570478507822200 : Int) * 1 * 810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogH0)) = N3.frac (232782940444465749478703108826616877701697448911842299883532554568153220150319603762103563131006402590747363409937095886222570478507822200) (810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (81007023695505573631112245016366846681852337419939524747768594290713340161535053890742482345512647574671273100611397961749395287961864946631889171121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (207762054970756702849887787768286272383713681004690472476517752156790964611279855734316522381755639618262768071655757644546910117310471264445230236265730935507267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365717991475 : Int) * (5724741902295319235546592898754107803855785267192066271205523866132655061093416908206307826778314313933953743171473996262609958648681640625 : Int) * (207762054970756702849887787768286272383713681004690472476517752156790964611279855734316522381755639618262768071655757644546910117310471264445230236265730935507267 : Int) = (2093641110220214843118032378711850335931761048476378689760376815247211384852077849014015343334937330978168168758229466428353370718328654766082763671875 : Int) * 2564741247027 * 81007023695505573631112245016366846681852337419939524747768594290713340161535053890742482345512647574671273100611397961749395287961864946631889171121 := rfl
  have hBridge31 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogP6) = N3.frac (2093641110220214843118032378711850335931761048476378689760376815247211384852077849014015343334937330978168168758229466428353370718328654766082763671875) (207762054970756702849887787768286272383713681004690472476517752156790964611279855734316522381755639618262768071655757644546910117310471264445230236265730935507267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2564741247027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (365717991475 : Int) * (365717991475 : Int) * (6577897664201611036338729 : Int) = (133749649288508172675625 : Int) * 2564741247027 * 2564741247027 := rfl
  have hBridge36 : (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) = N3.frac (133749649288508172675625) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G029082P08LogY ^ 2) = (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogY) := pow_two q11EdgeS002G029082P08LogY
  have hBridge38 : (q11EdgeS002G029082P08LogY ^ 2) = N3.frac (133749649288508172675625) (6577897664201611036338729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6577897664201611036338729 - (133749649288508172675625 : Int) * 1) * (6577897664201611036338729 : Int) = (6444148014913102863663104 : Int) * 1 * 6577897664201611036338729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G029082P08LogY ^ 2)) = N3.frac (6444148014913102863663104) (6577897664201611036338729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (207762054970756702849887787768286272383713681004690472476517752156790964611279855734316522381755639618262768071655757644546910117310471264445230236265730935507267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6577897664201611036338729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (203537589433837889783561538465309391773362383223251810945714815269665386466825026442578432854784809484409585788697953573347020480757916516082060802070013796155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6444148014913102863663104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2093641110220214843118032378711850335931761048476378689760376815247211384852077849014015343334937330978168168758229466428353370718328654766082763671875 : Int) * 6577897664201611036338729 * (203537589433837889783561538465309391773362383223251810945714815269665386466825026442578432854784809484409585788697953573347020480757916516082060802070013796155392 : Int) = (2093641110220214843118032378711850335931761048476378689760376815247211384852077849014015343334937330978168168758229466428353370718328654766082763671875 : Int) * 207762054970756702849887787768286272383713681004690472476517752156790964611279855734316522381755639618262768071655757644546910117310471264445230236265730935507267 * (6444148014913102863663104 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogP6) / ((1 : Rat) - (q11EdgeS002G029082P08LogY ^ 2))) = N3.frac (2093641110220214843118032378711850335931761048476378689760376815247211384852077849014015343334937330978168168758229466428353370718328654766082763671875) (203537589433837889783561538465309391773362383223251810945714815269665386466825026442578432854784809484409585788697953573347020480757916516082060802070013796155392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203537589433837889783561538465309391773362383223251810945714815269665386466825026442578432854784809484409585788697953573347020480757916516082060802070013796155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (101768794716918944891780769232654695886681191611625905472857407634832693233412513221289216427392404742204792894348976786673510240378958258041030401035006898077696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2093641110220214843118032378711850335931761048476378689760376815247211384852077849014015343334937330978168168758229466428353370718328654766082763671875 : Int) * (101768794716918944891780769232654695886681191611625905472857407634832693233412513221289216427392404742204792894348976786673510240378958258041030401035006898077696 : Int) = (2093641110220214843118032378711850335931761048476378689760376815247211384852077849014015343334937330978168168758229466428353370718328654766082763671875 : Int) * 1 * 203537589433837889783561538465309391773362383223251810945714815269665386466825026442578432854784809484409585788697953573347020480757916516082060802070013796155392 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogP6) / ((1 : Rat) - (q11EdgeS002G029082P08LogY ^ 2)))) = N3.frac (2093641110220214843118032378711850335931761048476378689760376815247211384852077849014015343334937330978168168758229466428353370718328654766082763671875) (101768794716918944891780769232654695886681191611625905472857407634832693233412513221289216427392404742204792894348976786673510240378958258041030401035006898077696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G029082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G029082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G029082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G029082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((366307404813 : Int) * 1099511627776 - (1465229619251 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G029082P08LogUp - q11EdgeS002G029082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465229619251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1465229619251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1465229619251 : Int) = (1 : Int) * 1099511627776 * (1465229619251 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G029082P08LogUp - q11EdgeS002G029082P08LogDown) / q11EdgeS002G029082P08LogDown) = N3.frac (1) (1465229619251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (101768794716918944891780769232654695886681191611625905472857407634832693233412513221289216427392404742204792894348976786673510240378958258041030401035006898077696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((232782940444465749478703108826616877701697448911842299883532554568153220150319603762103563131006402590747363409937095886222570478507822200 : Int) * 101768794716918944891780769232654695886681191611625905472857407634832693233412513221289216427392404742204792894348976786673510240378958258041030401035006898077696 - (2093641110220214843118032378711850335931761048476378689760376815247211384852077849014015343334937330978168168758229466428353370718328654766082763671875 : Int) * 810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757) * (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Int) = (2250131585195048144001991919083312414817964855747785564029865690812612414972826614949060103027558412573617107660552014120084369206891027709605115472954741495428825 : Int) * 810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757 * 101768794716918944891780769232654695886681191611625905472857407634832693233412513221289216427392404742204792894348976786673510240378958258041030401035006898077696 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogP6) / ((1 : Rat) - (q11EdgeS002G029082P08LogY ^ 2))))) = N3.frac (2250131585195048144001991919083312414817964855747785564029865690812612414972826614949060103027558412573617107660552014120084369206891027709605115472954741495428825) (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G029082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2250131585195048144001991919083312414817964855747785564029865690812612414972826614949060103027558412573617107660552014120084369206891027709605115472954741495428825 : Int) * 1 + (0 : Int) * 7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592) * (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Int) = (2250131585195048144001991919083312414817964855747785564029865690812612414972826614949060103027558412573617107660552014120084369206891027709605115472954741495428825 : Int) * 7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogP6) / ((1 : Rat) - (q11EdgeS002G029082P08LogY ^ 2))))) + ((q11EdgeS002G029082P08LogK : Rat) * L2.lo)) = N3.frac (2250131585195048144001991919083312414817964855747785564029865690812612414972826614949060103027558412573617107660552014120084369206891027709605115472954741495428825) (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (101768794716918944891780769232654695886681191611625905472857407634832693233412513221289216427392404742204792894348976786673510240378958258041030401035006898077696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((232782940444465749478703108826616877701697448911842299883532554568153220150319603762103563131006402590747363409937095886222570478507822200 : Int) * 101768794716918944891780769232654695886681191611625905472857407634832693233412513221289216427392404742204792894348976786673510240378958258041030401035006898077696 + (2093641110220214843118032378711850335931761048476378689760376815247211384852077849014015343334937330978168168758229466428353370718328654766082763671875 : Int) * 810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757) * (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Int) = (2250131585517468874975905004923489401139589807481276765495228009035710444520897168216280091775716775447197456631189912108851707036857446800227728306931487100897575 : Int) * 810678378281417878637544031108856485745234660962009500529321687013059286053082992536396975853035010956486324103582140788998052060825138757 * 101768794716918944891780769232654695886681191611625905472857407634832693233412513221289216427392404742204792894348976786673510240378958258041030401035006898077696 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogP6) / ((1 : Rat) - (q11EdgeS002G029082P08LogY ^ 2))))) = N3.frac (2250131585517468874975905004923489401139589807481276765495228009035710444520897168216280091775716775447197456631189912108851707036857446800227728306931487100897575) (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465229619251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2250131585517468874975905004923489401139589807481276765495228009035710444520897168216280091775716775447197456631189912108851707036857446800227728306931487100897575 : Int) * 1465229619251 + (1 : Int) * 7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592) * (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Int) = (2250131585522816976795747062866413610268098036942627072910284616323848271851126371506146997948518266034275222377470017746375380858766051119268674544989947912784167 : Int) * 7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 * 1465229619251 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogP6) / ((1 : Rat) - (q11EdgeS002G029082P08LogY ^ 2))))) + ((q11EdgeS002G029082P08LogUp - q11EdgeS002G029082P08LogDown) / q11EdgeS002G029082P08LogDown)) = N3.frac (2250131585522816976795747062866413610268098036942627072910284616323848271851126371506146997948518266034275222377470017746375380858766051119268674544989947912784167) (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G029082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2250131585522816976795747062866413610268098036942627072910284616323848271851126371506146997948518266034275222377470017746375380858766051119268674544989947912784167 : Int) * 1 + (0 : Int) * 7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592) * (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Int) = (2250131585522816976795747062866413610268098036942627072910284616323848271851126371506146997948518266034275222377470017746375380858766051119268674544989947912784167 : Int) * 7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogP6) / ((1 : Rat) - (q11EdgeS002G029082P08LogY ^ 2))))) + ((q11EdgeS002G029082P08LogUp - q11EdgeS002G029082P08LogDown) / q11EdgeS002G029082P08LogDown)) + ((q11EdgeS002G029082P08LogK : Rat) * L2.hi)) = N3.frac (2250131585522816976795747062866413610268098036942627072910284616323848271851126371506146997948518266034275222377470017746375380858766051119268674544989947912784167) (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315720212361 : Int) * 7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 ≤ (2250131585195048144001991919083312414817964855747785564029865690812612414972826614949060103027558412573617107660552014120084369206891027709605115472954741495428825 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7351466880322577767285889687681737722024906360654029768548514654149372260065376258606294268813559735411609637154557435459953900697947480760650277689604926485823488 rfl
  have hInt114 : (2250131585195048144001991919083312414817964855747785564029865690812612414972826614949060103027558412573617107660552014120084369206891027709605115472954741495428825 : Int) * 1099511627776 < ((315720212361 : Int)+1) * 7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 484730312880180989381229543232673861249545393441164952861505733732745118907387259432975396095655429738159415710313777113906387811232305108509063190090604666159103 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogP6) / ((1 : Rat) - (q11EdgeS002G029082P08LogY ^ 2))))) + ((q11EdgeS002G029082P08LogK : Rat) * L2.lo))) = N3.frac (315720212361) 1099511627776 := root129_rdn_cert (315720212361 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315720212408 : Int)-1) * 7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 < (2250131585522816976795747062866413610268098036942627072910284616323848271851126371506146997948518266034275222377470017746375380858766051119268674544989947912784167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7272038872296962789128927156326263982929465715716444705343406785289504090665395732021925021864292627144088818433982667893270260952962854582282446350143792923803647 rfl
  have hInt118 : (2250131585522816976795747062866413610268098036942627072910284616323848271851126371506146997948518266034275222377470017746375380858766051119268674544989947912784167 : Int) * 1099511627776 ≤ (315720212408 : Int) * 7836197193202758756667119230914411583274451754095194721410020387882117378972763518039269664909215165149769052864871212573860288509179785869159340879695531151982592 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 564158320905795967538192074588147600344986038378750016066613602592613288307367786017344643044922538005680234430888544680590027556216931286876894529551738228178944 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogP6) / ((1 : Rat) - (q11EdgeS002G029082P08LogY ^ 2))))) + ((q11EdgeS002G029082P08LogUp - q11EdgeS002G029082P08LogDown) / q11EdgeS002G029082P08LogDown)) + ((q11EdgeS002G029082P08LogK : Rat) * L2.hi))) = N3.frac (315720212408) 1099511627776 := root129_rup_cert (315720212408 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G029082P08LogPositive.lo = N3.frac (315720212361) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G029082P08LogPositive.hi = N3.frac (39465026551) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315720212361 : Int) * 1099511627776 = (315720212361 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogP6) / ((1 : Rat) - (q11EdgeS002G029082P08LogY ^ 2))))) + ((q11EdgeS002G029082P08LogK : Rat) * L2.lo))) = q11EdgeS002G029082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315720212408 : Int) * 137438953472 = (39465026551 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P08LogY * q11EdgeS002G029082P08LogP6) / ((1 : Rat) - (q11EdgeS002G029082P08LogY ^ 2))))) + ((q11EdgeS002G029082P08LogUp - q11EdgeS002G029082P08LogDown) / q11EdgeS002G029082P08LogDown)) + ((q11EdgeS002G029082P08LogK : Rat) * L2.hi))) = q11EdgeS002G029082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G029082P08LogValue : QI := ⟨((315720212361 : Rat) / 1099511627776), ((39465026551 : Rat) / 137438953472)⟩
theorem q11EdgeS002G029082P08LogValue_exact : logI q11EdgeS002G029082P08LogArgument = q11EdgeS002G029082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082P08LogArgument q11EdgeS002G029082P08LogK q11EdgeS002G029082P08LogPositive q11EdgeS002G029082P08LogValue q11EdgeS002G029082P08LogK_exact q11EdgeS002G029082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P08LogArgument = N3.frac (515584434075932104633597594728596477921) (386895728095051713413007314598025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt7 : (0 : Int) * 386895728095051713413007314598025000000 < (515584434075932104633597594728596477921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515584434075932104633597594728596477920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P08LogPositive.lo = N3.frac (315720212361) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G029082P08LogPositive.hi = N3.frac (39465026551) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G029082P08LogValue.lo = N3.frac (315720212361) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G029082P08LogValue.hi = N3.frac (39465026551) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315720212361 : Int) * 1099511627776 = (315720212361 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G029082P08LogPositive.lo = q11EdgeS002G029082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39465026551 : Int) * 137438953472 = (39465026551 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G029082P08LogPositive.hi = q11EdgeS002G029082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082P08AtanMagnitude : Rat := ((22392128572020384911 : Rat) / 3765237321875000000)
def q11EdgeS002G029082P08AtanReduced : Rat := ((3765237321875000000 : Rat) / 22392128572020384911)
def q11EdgeS002G029082P08AtanRatio : Rat := ((-7331179284520384911 : Rat) / 93333751609956539644)
def q11EdgeS002G029082P08AtanDown : Rat := ((-21591109137 : Rat) / 274877906944)
def q11EdgeS002G029082P08AtanUp : Rat := ((-86364436547 : Rat) / 1099511627776)
def q11EdgeS002G029082P08AtanIndex : Nat := 1
theorem q11EdgeS002G029082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082P08AtanArgument = q11EdgeS002G029082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082P08AtanArgument = N3.frac (22392128572020384911) (3765237321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (0 : Int) * 3765237321875000000 ≤ (22392128572020384911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22392128572020384911 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082P08AtanMagnitude = N3.frac (22392128572020384911) (3765237321875000000) := rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (22392128572020384911 : Int) * 3765237321875000000 = (22392128572020384911 : Int) * 3765237321875000000 := rfl
  have hBridge11 : q11EdgeS002G029082P08AtanArgument = q11EdgeS002G029082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082P08AtanMagnitude = q11EdgeS002G029082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G029082P08AtanMagnitude = N3.frac (22392128572020384911) (3765237321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (1 : Int) * 3765237321875000000 < (22392128572020384911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18626891250145384910 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22392128572020384911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (22392128572020384911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3765237321875000000 * (22392128572020384911 : Int) = (3765237321875000000 : Int) * 1 * (22392128572020384911 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082P08AtanMagnitude) = N3.frac (3765237321875000000) (22392128572020384911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082P08AtanReduced = N3.frac (3765237321875000000) (22392128572020384911) := rfl
  have hInt14 : (22392128572020384911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (22392128572020384911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3765237321875000000 : Int) * 22392128572020384911 = (3765237321875000000 : Int) * 22392128572020384911 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082P08AtanMagnitude) = q11EdgeS002G029082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082P08AtanIndex_exact : atIdx q11EdgeS002G029082P08AtanReduced = q11EdgeS002G029082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G029082P08AtanReduced = N3.frac (3765237321875000000) (22392128572020384911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (22392128572020384911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22392128572020384910 rfl
  have hInt12 : (1 : Int) * 22392128572020384911 ≤ (3765237321875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7729770002979615089 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G029082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (22392128572020384911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22392128572020384910 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3765237321875000000 : Int) * 8 < (3 : Int) * 22392128572020384911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37054487141061154732 rfl
  have hBridge25 : q11EdgeS002G029082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G029082P08AtanIndex]
theorem q11EdgeS002G029082P08AtanRatio_exact : (q11EdgeS002G029082P08AtanReduced - (q11EdgeS002G029082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082P08AtanReduced * ((q11EdgeS002G029082P08AtanIndex : Rat) / 4)) = q11EdgeS002G029082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G029082P08AtanReduced = N3.frac (3765237321875000000) (22392128572020384911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G029082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G029082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G029082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (22392128572020384911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89568514288081539644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3765237321875000000 : Int) * 4 - (1 : Int) * 22392128572020384911) * (89568514288081539644 : Int) = (-7331179284520384911 : Int) * 22392128572020384911 * 4 := rfl
  have hBridge16 : (q11EdgeS002G029082P08AtanReduced - ((q11EdgeS002G029082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-7331179284520384911) (89568514288081539644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (22392128572020384911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22392128572020384911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3765237321875000000 : Int) * (1 : Int) * (22392128572020384911 : Int) = (941309330468750000 : Int) * 22392128572020384911 * 4 := rfl
  have hBridge22 : (q11EdgeS002G029082P08AtanReduced * ((q11EdgeS002G029082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (941309330468750000) (22392128572020384911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22392128572020384911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22392128572020384911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 22392128572020384911 + (941309330468750000 : Int) * 1) * (22392128572020384911 : Int) = (23333437902489134911 : Int) * 1 * 22392128572020384911 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082P08AtanReduced * ((q11EdgeS002G029082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (23333437902489134911) (22392128572020384911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (89568514288081539644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22392128572020384911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93333751609956539644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23333437902489134911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-7331179284520384911 : Int) * 22392128572020384911 * (93333751609956539644 : Int) = (-7331179284520384911 : Int) * 89568514288081539644 * (23333437902489134911 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P08AtanReduced - ((q11EdgeS002G029082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P08AtanReduced * ((q11EdgeS002G029082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7331179284520384911) (93333751609956539644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082P08AtanRatio = N3.frac (-7331179284520384911) (93333751609956539644) := rfl
  have hInt35 : (93333751609956539644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (93333751609956539644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-7331179284520384911 : Int) * 93333751609956539644 = (-7331179284520384911 : Int) * 93333751609956539644 := rfl
  have hBridge38 : ((q11EdgeS002G029082P08AtanReduced - ((q11EdgeS002G029082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P08AtanReduced * ((q11EdgeS002G029082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082P08AtanDown_exact : rdn q11EdgeS002G029082P08AtanRatio = q11EdgeS002G029082P08AtanDown := by
  have hBridge1 : q11EdgeS002G029082P08AtanRatio = N3.frac (-7331179284520384911) (93333751609956539644) := rfl
  have hInt2 : 0 < (93333751609956539644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-86364436548 : Int) * 93333751609956539644 ≤ (-7331179284520384911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64184960174205620976 rfl
  have hInt4 : (-7331179284520384911 : Int) * 1099511627776 < ((-86364436548 : Int)+1) * 93333751609956539644 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29148791435750918667 rfl
  have hBridge5 : (rdn q11EdgeS002G029082P08AtanRatio) = N3.frac (-86364436548) 1099511627776 := root129_rdn_cert (-86364436548 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86364436548 : Int) * 274877906944 = (-21591109137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082P08AtanRatio) = q11EdgeS002G029082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082P08AtanUp_exact : rup q11EdgeS002G029082P08AtanRatio = q11EdgeS002G029082P08AtanUp := by
  have hBridge1 : q11EdgeS002G029082P08AtanRatio = N3.frac (-7331179284520384911) (93333751609956539644) := rfl
  have hInt2 : 0 < (93333751609956539644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-86364436547 : Int)-1) * 93333751609956539644 < (-7331179284520384911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64184960174205620975 rfl
  have hInt4 : (-7331179284520384911 : Int) * 1099511627776 ≤ (-86364436547 : Int) * 93333751609956539644 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29148791435750918668 rfl
  have hBridge5 : (rup q11EdgeS002G029082P08AtanRatio) = N3.frac (-86364436547) 1099511627776 := root129_rup_cert (-86364436547 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P08AtanUp = N3.frac (-86364436547) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86364436547 : Int) * 1099511627776 = (-86364436547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082P08AtanRatio) = q11EdgeS002G029082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082P08AtanH0 : Rat := ((946168079856958771368753445858825152557212086897654761073338942025498118958505928383149414133000083562515572909285117 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G029082P08AtanH1 : Rat := ((12501893725307391946029588719363150136974736702161932921692266231525917234171408528062210449641 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G029082P08AtanH2 : Rat := ((33068976474917722007512527105345180285704814390852440715471860670441917 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G029082P08AtanH3 : Rat := ((62499065142783220415646878670204556765865407431 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G029082P08AtanH4 : Rat := ((826940917041164953647575 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G029082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P08AtanP1 : Rat := ((466175993765844884769 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G029082P08AtanP2 : Rat := ((217320057163573048868836688760842888183361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G029082P08AtanP3 : Rat := ((101309393613478883620896564733186112614993519352572256788128609 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G029082P08AtanP4 : Rat := ((47228007245578657634434891766642107200659298218610858002709316395934369606757256321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G029082P08AtanP5 : Rat := ((22016563211288153349199400803931400411336810028896313215055451779563023819306203146971368563910841874849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G029082P08AtanP6 : Rat := ((10263593234330796012257686826550135417726235182874135984895638337834484119112401789168864109469313603644242007690512324274881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G029082P08AtanH6_exact : hsum (-q11EdgeS002G029082P08AtanDown ^ 2) 6 0 = q11EdgeS002G029082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21591109137 : Int) * (-21591109137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08AtanDown ^ 2) = (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) := pow_two q11EdgeS002G029082P08AtanDown
  have hBridge8 : (q11EdgeS002G029082P08AtanDown ^ 2) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P08AtanDown ^ 2)) = N3.frac (-466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082P08AtanH5_exact : hsum (-q11EdgeS002G029082P08AtanDown ^ 2) 5 1 = q11EdgeS002G029082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21591109137 : Int) * (-21591109137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08AtanDown ^ 2) = (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) := pow_two q11EdgeS002G029082P08AtanDown
  have hBridge8 : (q11EdgeS002G029082P08AtanDown ^ 2) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P08AtanDown ^ 2)) = N3.frac (-466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-466175993765844884769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH6)) = q11EdgeS002G029082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P08AtanDown ^ 2) 5 0 q11EdgeS002G029082P08AtanH6 q11EdgeS002G029082P08AtanH5 q11EdgeS002G029082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a0f1518ce41ecc80 : q11EdgeS002G029082P08AtanH4 = N3.frac (826940917041164953647575) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanH4_exact : hsum (-q11EdgeS002G029082P08AtanDown ^ 2) 4 2 = q11EdgeS002G029082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21591109137 : Int) * (-21591109137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08AtanDown ^ 2) = (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) := pow_two q11EdgeS002G029082P08AtanDown
  have hBridge8 : (q11EdgeS002G029082P08AtanDown ^ 2) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P08AtanDown ^ 2)) = N3.frac (-466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P08AtanH4 = N3.frac (826940917041164953647575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a0f1518ce41ecc80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-466175993765844884769 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-466175993765844884769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH5) = N3.frac (-466175993765844884769) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-466175993765844884769 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826940917041164953647575 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH5)) = N3.frac (826940917041164953647575) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826940917041164953647575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826940917041164953647575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH5)) = q11EdgeS002G029082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P08AtanDown ^ 2) 4 1 q11EdgeS002G029082P08AtanH5 q11EdgeS002G029082P08AtanH4 q11EdgeS002G029082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a8f574ebbbe84386 : q11EdgeS002G029082P08AtanH3 = N3.frac (62499065142783220415646878670204556765865407431) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanH3_exact : hsum (-q11EdgeS002G029082P08AtanDown ^ 2) 3 3 = q11EdgeS002G029082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21591109137 : Int) * (-21591109137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08AtanDown ^ 2) = (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) := pow_two q11EdgeS002G029082P08AtanDown
  have hBridge8 : (q11EdgeS002G029082P08AtanDown ^ 2) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P08AtanDown ^ 2)) = N3.frac (-466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P08AtanH3 = N3.frac (62499065142783220415646878670204556765865407431) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a8f574ebbbe84386
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P08AtanH4 = N3.frac (826940917041164953647575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a0f1518ce41ecc80
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-466175993765844884769 : Int) * (826940917041164953647575 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-42833333754144907273957712224747033567920575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH4) = N3.frac (-42833333754144907273957712224747033567920575) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-42833333754144907273957712224747033567920575 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62499065142783220415646878670204556765865407431 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH4)) = N3.frac (62499065142783220415646878670204556765865407431) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62499065142783220415646878670204556765865407431 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62499065142783220415646878670204556765865407431 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH4)) = q11EdgeS002G029082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P08AtanDown ^ 2) 3 2 q11EdgeS002G029082P08AtanH4 q11EdgeS002G029082P08AtanH3 q11EdgeS002G029082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_50f6dacb64ca2e4c : q11EdgeS002G029082P08AtanH2 = N3.frac (33068976474917722007512527105345180285704814390852440715471860670441917) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanH2_exact : hsum (-q11EdgeS002G029082P08AtanDown ^ 2) 2 4 = q11EdgeS002G029082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21591109137 : Int) * (-21591109137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08AtanDown ^ 2) = (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) := pow_two q11EdgeS002G029082P08AtanDown
  have hBridge8 : (q11EdgeS002G029082P08AtanDown ^ 2) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P08AtanDown ^ 2)) = N3.frac (-466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P08AtanH2 = N3.frac (33068976474917722007512527105345180285704814390852440715471860670441917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_50f6dacb64ca2e4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P08AtanH3 = N3.frac (62499065142783220415646878670204556765865407431) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a8f574ebbbe84386
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-466175993765844884769 : Int) * (62499065142783220415646878670204556765865407431 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-29135563802373243903447096372600940843229507543508916249557431318439 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH3) = N3.frac (-29135563802373243903447096372600940843229507543508916249557431318439) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-29135563802373243903447096372600940843229507543508916249557431318439 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33068976474917722007512527105345180285704814390852440715471860670441917 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH3)) = N3.frac (33068976474917722007512527105345180285704814390852440715471860670441917) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33068976474917722007512527105345180285704814390852440715471860670441917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33068976474917722007512527105345180285704814390852440715471860670441917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH3)) = q11EdgeS002G029082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P08AtanDown ^ 2) 2 3 q11EdgeS002G029082P08AtanH3 q11EdgeS002G029082P08AtanH2 q11EdgeS002G029082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_023d342382938861 : q11EdgeS002G029082P08AtanH1 = N3.frac (12501893725307391946029588719363150136974736702161932921692266231525917234171408528062210449641) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanH1_exact : hsum (-q11EdgeS002G029082P08AtanDown ^ 2) 1 5 = q11EdgeS002G029082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21591109137 : Int) * (-21591109137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08AtanDown ^ 2) = (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) := pow_two q11EdgeS002G029082P08AtanDown
  have hBridge8 : (q11EdgeS002G029082P08AtanDown ^ 2) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P08AtanDown ^ 2)) = N3.frac (-466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P08AtanH1 = N3.frac (12501893725307391946029588719363150136974736702161932921692266231525917234171408528062210449641) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_023d342382938861
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P08AtanH2 = N3.frac (33068976474917722007512527105345180285704814390852440715471860670441917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_50f6dacb64ca2e4c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-466175993765844884769 : Int) * (33068976474917722007512527105345180285704814390852440715471860670441917 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-15415962971014115128012240412873111700769534273411460742119645499023857456915194009172462173 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH2) = N3.frac (-15415962971014115128012240412873111700769534273411460742119645499023857456915194009172462173) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-15415962971014115128012240412873111700769534273411460742119645499023857456915194009172462173 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12501893725307391946029588719363150136974736702161932921692266231525917234171408528062210449641 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH2)) = N3.frac (12501893725307391946029588719363150136974736702161932921692266231525917234171408528062210449641) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12501893725307391946029588719363150136974736702161932921692266231525917234171408528062210449641 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12501893725307391946029588719363150136974736702161932921692266231525917234171408528062210449641 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH2)) = q11EdgeS002G029082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P08AtanDown ^ 2) 1 4 q11EdgeS002G029082P08AtanH2 q11EdgeS002G029082P08AtanH1 q11EdgeS002G029082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_29915687de149c60 : q11EdgeS002G029082P08AtanH0 = N3.frac (946168079856958771368753445858825152557212086897654761073338942025498118958505928383149414133000083562515572909285117) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanH0_exact : hsum (-q11EdgeS002G029082P08AtanDown ^ 2) 0 6 = q11EdgeS002G029082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21591109137 : Int) * (-21591109137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P08AtanDown ^ 2) = (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) := pow_two q11EdgeS002G029082P08AtanDown
  have hBridge8 : (q11EdgeS002G029082P08AtanDown ^ 2) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P08AtanDown ^ 2)) = N3.frac (-466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P08AtanH0 = N3.frac (946168079856958771368753445858825152557212086897654761073338942025498118958505928383149414133000083562515572909285117) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_29915687de149c60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P08AtanH1 = N3.frac (12501893725307391946029588719363150136974736702161932921692266231525917234171408528062210449641) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_023d342382938861
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-466175993765844884769 : Int) * (12501893725307391946029588719363150136974736702161932921692266231525917234171408528062210449641 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1942694243783384676710956550880554627519139297920049374166868014164561168145701954006367625168199044393913107472643 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH1) = N3.frac (-1942694243783384676710956550880554627519139297920049374166868014164561168145701954006367625168199044393913107472643) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1942694243783384676710956550880554627519139297920049374166868014164561168145701954006367625168199044393913107472643 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946168079856958771368753445858825152557212086897654761073338942025498118958505928383149414133000083562515572909285117 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH1)) = N3.frac (946168079856958771368753445858825152557212086897654761073338942025498118958505928383149414133000083562515572909285117) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946168079856958771368753445858825152557212086897654761073338942025498118958505928383149414133000083562515572909285117 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946168079856958771368753445858825152557212086897654761073338942025498118958505928383149414133000083562515572909285117 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P08AtanDown ^ 2)) * q11EdgeS002G029082P08AtanH1)) = q11EdgeS002G029082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P08AtanDown ^ 2) 0 5 q11EdgeS002G029082P08AtanH1 q11EdgeS002G029082P08AtanH0 q11EdgeS002G029082P08AtanH1_exact hBridge33
theorem q11EdgeS002G029082P08AtanP0_exact : (q11EdgeS002G029082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G029082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1f9ee88d1bf84c0c : q11EdgeS002G029082P08AtanP1 = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanP1_exact : (q11EdgeS002G029082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G029082P08AtanP1 = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1f9ee88d1bf84c0c
  have hBridge2 : q11EdgeS002G029082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21591109137 : Int) * (-21591109137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P08AtanDown ^ 2) = (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) := pow_two q11EdgeS002G029082P08AtanDown
  have hBridge10 : (q11EdgeS002G029082P08AtanDown ^ 2) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (466175993765844884769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P08AtanP0 * (q11EdgeS002G029082P08AtanDown ^ 2)) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (466175993765844884769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (466175993765844884769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P08AtanP0 * (q11EdgeS002G029082P08AtanDown ^ 2)) = q11EdgeS002G029082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P08AtanDown ^ 2) 0 q11EdgeS002G029082P08AtanP0 q11EdgeS002G029082P08AtanP1 q11EdgeS002G029082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cfd40616e8d382b9 : q11EdgeS002G029082P08AtanP2 = N3.frac (217320057163573048868836688760842888183361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanP2_exact : (q11EdgeS002G029082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G029082P08AtanP2 = N3.frac (217320057163573048868836688760842888183361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cfd40616e8d382b9
  have hBridge2 : q11EdgeS002G029082P08AtanP1 = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1f9ee88d1bf84c0c
  have hBridge3 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21591109137 : Int) * (-21591109137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P08AtanDown ^ 2) = (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) := pow_two q11EdgeS002G029082P08AtanDown
  have hBridge10 : (q11EdgeS002G029082P08AtanDown ^ 2) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (466175993765844884769 : Int) * (466175993765844884769 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (217320057163573048868836688760842888183361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P08AtanP1 * (q11EdgeS002G029082P08AtanDown ^ 2)) = N3.frac (217320057163573048868836688760842888183361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217320057163573048868836688760842888183361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (217320057163573048868836688760842888183361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P08AtanP1 * (q11EdgeS002G029082P08AtanDown ^ 2)) = q11EdgeS002G029082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P08AtanDown ^ 2) 1 q11EdgeS002G029082P08AtanP1 q11EdgeS002G029082P08AtanP2 q11EdgeS002G029082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2e01de67862b5a91 : q11EdgeS002G029082P08AtanP3 = N3.frac (101309393613478883620896564733186112614993519352572256788128609) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanP3_exact : (q11EdgeS002G029082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G029082P08AtanP3 = N3.frac (101309393613478883620896564733186112614993519352572256788128609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2e01de67862b5a91
  have hBridge2 : q11EdgeS002G029082P08AtanP2 = N3.frac (217320057163573048868836688760842888183361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cfd40616e8d382b9
  have hBridge3 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21591109137 : Int) * (-21591109137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P08AtanDown ^ 2) = (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) := pow_two q11EdgeS002G029082P08AtanDown
  have hBridge10 : (q11EdgeS002G029082P08AtanDown ^ 2) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217320057163573048868836688760842888183361 : Int) * (466175993765844884769 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (101309393613478883620896564733186112614993519352572256788128609 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P08AtanP2 * (q11EdgeS002G029082P08AtanDown ^ 2)) = N3.frac (101309393613478883620896564733186112614993519352572256788128609) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101309393613478883620896564733186112614993519352572256788128609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (101309393613478883620896564733186112614993519352572256788128609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P08AtanP2 * (q11EdgeS002G029082P08AtanDown ^ 2)) = q11EdgeS002G029082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P08AtanDown ^ 2) 2 q11EdgeS002G029082P08AtanP2 q11EdgeS002G029082P08AtanP3 q11EdgeS002G029082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_285c64109883583a : q11EdgeS002G029082P08AtanP4 = N3.frac (47228007245578657634434891766642107200659298218610858002709316395934369606757256321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanP4_exact : (q11EdgeS002G029082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G029082P08AtanP4 = N3.frac (47228007245578657634434891766642107200659298218610858002709316395934369606757256321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_285c64109883583a
  have hBridge2 : q11EdgeS002G029082P08AtanP3 = N3.frac (101309393613478883620896564733186112614993519352572256788128609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2e01de67862b5a91
  have hBridge3 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21591109137 : Int) * (-21591109137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P08AtanDown ^ 2) = (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) := pow_two q11EdgeS002G029082P08AtanDown
  have hBridge10 : (q11EdgeS002G029082P08AtanDown ^ 2) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101309393613478883620896564733186112614993519352572256788128609 : Int) * (466175993765844884769 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (47228007245578657634434891766642107200659298218610858002709316395934369606757256321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P08AtanP3 * (q11EdgeS002G029082P08AtanDown ^ 2)) = N3.frac (47228007245578657634434891766642107200659298218610858002709316395934369606757256321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47228007245578657634434891766642107200659298218610858002709316395934369606757256321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (47228007245578657634434891766642107200659298218610858002709316395934369606757256321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P08AtanP3 * (q11EdgeS002G029082P08AtanDown ^ 2)) = q11EdgeS002G029082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P08AtanDown ^ 2) 3 q11EdgeS002G029082P08AtanP3 q11EdgeS002G029082P08AtanP4 q11EdgeS002G029082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_099c8c77e9ad1cda : q11EdgeS002G029082P08AtanP5 = N3.frac (22016563211288153349199400803931400411336810028896313215055451779563023819306203146971368563910841874849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanP5_exact : (q11EdgeS002G029082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G029082P08AtanP5 = N3.frac (22016563211288153349199400803931400411336810028896313215055451779563023819306203146971368563910841874849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_099c8c77e9ad1cda
  have hBridge2 : q11EdgeS002G029082P08AtanP4 = N3.frac (47228007245578657634434891766642107200659298218610858002709316395934369606757256321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_285c64109883583a
  have hBridge3 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21591109137 : Int) * (-21591109137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P08AtanDown ^ 2) = (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) := pow_two q11EdgeS002G029082P08AtanDown
  have hBridge10 : (q11EdgeS002G029082P08AtanDown ^ 2) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47228007245578657634434891766642107200659298218610858002709316395934369606757256321 : Int) * (466175993765844884769 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (22016563211288153349199400803931400411336810028896313215055451779563023819306203146971368563910841874849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P08AtanP4 * (q11EdgeS002G029082P08AtanDown ^ 2)) = N3.frac (22016563211288153349199400803931400411336810028896313215055451779563023819306203146971368563910841874849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22016563211288153349199400803931400411336810028896313215055451779563023819306203146971368563910841874849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (22016563211288153349199400803931400411336810028896313215055451779563023819306203146971368563910841874849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P08AtanP4 * (q11EdgeS002G029082P08AtanDown ^ 2)) = q11EdgeS002G029082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P08AtanDown ^ 2) 4 q11EdgeS002G029082P08AtanP4 q11EdgeS002G029082P08AtanP5 q11EdgeS002G029082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_879adccffd20313d : q11EdgeS002G029082P08AtanP6 = N3.frac (10263593234330796012257686826550135417726235182874135984895638337834484119112401789168864109469313603644242007690512324274881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanP6_exact : (q11EdgeS002G029082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G029082P08AtanP6 = N3.frac (10263593234330796012257686826550135417726235182874135984895638337834484119112401789168864109469313603644242007690512324274881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_879adccffd20313d
  have hBridge2 : q11EdgeS002G029082P08AtanP5 = N3.frac (22016563211288153349199400803931400411336810028896313215055451779563023819306203146971368563910841874849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_099c8c77e9ad1cda
  have hBridge3 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21591109137 : Int) * (-21591109137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466175993765844884769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P08AtanDown ^ 2) = (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanDown) := pow_two q11EdgeS002G029082P08AtanDown
  have hBridge10 : (q11EdgeS002G029082P08AtanDown ^ 2) = N3.frac (466175993765844884769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22016563211288153349199400803931400411336810028896313215055451779563023819306203146971368563910841874849 : Int) * (466175993765844884769 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (10263593234330796012257686826550135417726235182874135984895638337834484119112401789168864109469313603644242007690512324274881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P08AtanP5 * (q11EdgeS002G029082P08AtanDown ^ 2)) = N3.frac (10263593234330796012257686826550135417726235182874135984895638337834484119112401789168864109469313603644242007690512324274881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10263593234330796012257686826550135417726235182874135984895638337834484119112401789168864109469313603644242007690512324274881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (10263593234330796012257686826550135417726235182874135984895638337834484119112401789168864109469313603644242007690512324274881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P08AtanP5 * (q11EdgeS002G029082P08AtanDown ^ 2)) = q11EdgeS002G029082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P08AtanDown ^ 2) 5 q11EdgeS002G029082P08AtanP5 q11EdgeS002G029082P08AtanP6 q11EdgeS002G029082P08AtanP5_exact hBridge19
def q11EdgeS002G029082P08AtanSeries : QI := ⟨((-1543557867238743044488300496043879794340011943077621656582747690080446611563056739578472732580704928377381577160803882161999411294074041079912396071509 : Rat) / (385 * 2 ^ 494)), ((-1543557867220820612643312252838088088799678419613031409048048280401264074997753576094004719760375111115692704198911313135437592815900755871372162522539 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS002G029082P08AtanShifted : QI := ⟨((312846862788909671584877949758729226123133949674933818666173974278361993226658801679002381022716941897950097948774228308141651095597520803388198046701630869610094523 : Rat) / (36716461181640625 * 2 ^ 494)), ((312846862790618887882444480363763306858715320219801076722319249803992768660559063820885718287571712367627852947952981533209116295695843892307826062867143301248131141 : Rat) / (36716461181640625 * 2 ^ 494))⟩
def q11EdgeS002G029082P08AtanPositive : QI := ⟨((2636993754498844909555008462006764326494643443431650233549543781618056949643088452886261308856988652143481567683459415347371357804321817754478044001484016000264757179 : Rat) / (36716461181640625 * 2 ^ 494)), ((2636993754500554125861964626923295727613677274394254749634698512494672208616682273070767834555012248892427430883258828016942989945683746701325386631997387727550619717 : Rat) / (36716461181640625 * 2 ^ 494))⟩
def q11EdgeS002G029082P08AtanValue : QI := ⟨((1543939411939 : Rat) / 1099511627776), ((1543939411941 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d99d8123c387a51d : q11EdgeS002G029082P08AtanSeries.lo = N3.frac (-1543557867238743044488300496043879794340011943077621656582747690080446611563056739578472732580704928377381577160803882161999411294074041079912396071509) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a18c8bdfea0a427 : q11EdgeS002G029082P08AtanSeries.hi = N3.frac (-1543557867220820612643312252838088088799678419613031409048048280401264074997753576094004719760375111115692704198911313135437592815900755871372162522539) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanSeries_exact : atser q11EdgeS002G029082P08AtanRatio = q11EdgeS002G029082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082P08AtanRatio q11EdgeS002G029082P08AtanDown q11EdgeS002G029082P08AtanUp q11EdgeS002G029082P08AtanH0 q11EdgeS002G029082P08AtanP6 q11EdgeS002G029082P08AtanSeries
    q11EdgeS002G029082P08AtanDown_exact q11EdgeS002G029082P08AtanUp_exact q11EdgeS002G029082P08AtanH0_exact q11EdgeS002G029082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P08AtanDown = N3.frac (-21591109137) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G029082P08AtanUp = N3.frac (-86364436547) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082P08AtanH0 = N3.frac (946168079856958771368753445858825152557212086897654761073338942025498118958505928383149414133000083562515572909285117) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_29915687de149c60
  have hBridge7 : q11EdgeS002G029082P08AtanP6 = N3.frac (10263593234330796012257686826550135417726235182874135984895638337834484119112401789168864109469313603644242007690512324274881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_879adccffd20313d
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-21591109137 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21591109136 rfl
  have hBridge11 : q11EdgeS002G029082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-21591109137 : Int) * (946168079856958771368753445858825152557212086897654761073338942025498118958505928383149414133000083562515572909285117 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-20428818274137328181532186521182714563463440804662791695682120358264645723221310274182084952323215037428393496946455561796814029 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanH0) = N3.frac (-20428818274137328181532186521182714563463440804662791695682120358264645723221310274182084952323215037428393496946455561796814029) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G029082P08AtanDown) = N3.frac (21591109137) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21591109137) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21591109137 : Int) * (10263593234330796012257686826550135417726235182874135984895638337834484119112401789168864109469313603644242007690512324274881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (221602361660211031860740106039211163006256228221564623384460710907465622857849174600139009509874265168761590109685844912862490058687697 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G029082P08AtanDown) * q11EdgeS002G029082P08AtanP6) = N3.frac (221602361660211031860740106039211163006256228221564623384460710907465622857849174600139009509874265168761590109685844912862490058687697) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (221602361660211031860740106039211163006256228221564623384460710907465622857849174600139009509874265168761590109685844912862490058687697 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (17046335512323925527749238926093166385096632940120355644958516223651201758296090353856846885374943474520122316129680377912499235283669 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G029082P08AtanDown) * q11EdgeS002G029082P08AtanP6) / (13 : Rat)) = N3.frac (17046335512323925527749238926093166385096632940120355644958516223651201758296090353856846885374943474520122316129680377912499235283669) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-20428818274137328181532186521182714563463440804662791695682120358264645723221310274182084952323215037428393496946455561796814029 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (17046335512323925527749238926093166385096632940120355644958516223651201758296090353856846885374943474520122316129680377912499235283669 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-1543557867238743044488300496043879794340011943077621656582747690080446611563056739578472732580704928377381577160803882161999411294074041079912396071509 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanH0) - (((-q11EdgeS002G029082P08AtanDown) * q11EdgeS002G029082P08AtanP6) / (13 : Rat))) = N3.frac (-1543557867238743044488300496043879794340011943077621656582747690080446611563056739578472732580704928377381577160803882161999411294074041079912396071509) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-20428818274137328181532186521182714563463440804662791695682120358264645723221310274182084952323215037428393496946455561796814029 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (17046335512323925527749238926093166385096632940120355644958516223651201758296090353856846885374943474520122316129680377912499235283669 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-1543557867238729918809956006621223427426038851339505132175383797406599993505564528153118844591132458605279838454328501667815991440183048455501227646379 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanH0) + (((-q11EdgeS002G029082P08AtanDown) * q11EdgeS002G029082P08AtanP6) / (13 : Rat))) = N3.frac (-1543557867238729918809956006621223427426038851339505132175383797406599993505564528153118844591132458605279838454328501667815991440183048455501227646379) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-86364436547 : Int) * 274877906944 - (-21591109137 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G029082P08AtanUp - q11EdgeS002G029082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-1543557867238729918809956006621223427426038851339505132175383797406599993505564528153118844591132458605279838454328501667815991440183048455501227646379 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 494 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-1543557867220820612643312252838088088799678419613031409048048280401264074997753576094004719760375111115692704198911313135437592815900755871372162522539 : Int) * ((385 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanH0) + (((-q11EdgeS002G029082P08AtanDown) * q11EdgeS002G029082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P08AtanUp - q11EdgeS002G029082P08AtanDown)) = N3.frac (-1543557867220820612643312252838088088799678419613031409048048280401264074997753576094004719760375111115692704198911313135437592815900755871372162522539) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G029082P08AtanSeries.lo = N3.frac (-1543557867238743044488300496043879794340011943077621656582747690080446611563056739578472732580704928377381577160803882161999411294074041079912396071509) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d99d8123c387a51d
  have hBridge53 : q11EdgeS002G029082P08AtanSeries.hi = N3.frac (-1543557867220820612643312252838088088799678419613031409048048280401264074997753576094004719760375111115692704198911313135437592815900755871372162522539) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a18c8bdfea0a427
  have hInt54 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-1543557867238743044488300496043879794340011943077621656582747690080446611563056739578472732580704928377381577160803882161999411294074041079912396071509 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (-1543557867238743044488300496043879794340011943077621656582747690080446611563056739578472732580704928377381577160803882161999411294074041079912396071509 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanH0) - (((-q11EdgeS002G029082P08AtanDown) * q11EdgeS002G029082P08AtanP6) / (13 : Rat))) = q11EdgeS002G029082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-1543557867220820612643312252838088088799678419613031409048048280401264074997753576094004719760375111115692704198911313135437592815900755871372162522539 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (-1543557867220820612643312252838088088799678419613031409048048280401264074997753576094004719760375111115692704198911313135437592815900755871372162522539 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G029082P08AtanDown * q11EdgeS002G029082P08AtanH0) + (((-q11EdgeS002G029082P08AtanDown) * q11EdgeS002G029082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P08AtanUp - q11EdgeS002G029082P08AtanDown)) = q11EdgeS002G029082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_731cbba55f2c7baf : q11EdgeS002G029082P08AtanShifted.lo = N3.frac (312846862788909671584877949758729226123133949674933818666173974278361993226658801679002381022716941897950097948774228308141651095597520803388198046701630869610094523) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a196ec2965d099c : q11EdgeS002G029082P08AtanShifted.hi = N3.frac (312846862790618887882444480363763306858715320219801076722319249803992768660559063820885718287571712367627852947952981533209116295695843892307826062867143301248131141) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanShifted_exact : atanS q11EdgeS002G029082P08AtanReduced = q11EdgeS002G029082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082P08AtanReduced q11EdgeS002G029082P08AtanRatio q11EdgeS002G029082P08AtanIndex q11EdgeS002G029082P08AtanSeries q11EdgeS002G029082P08AtanShifted
    q11EdgeS002G029082P08AtanIndex_exact q11EdgeS002G029082P08AtanRatio_exact q11EdgeS002G029082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G029082P08AtanSeries.lo = N3.frac (-1543557867238743044488300496043879794340011943077621656582747690080446611563056739578472732580704928377381577160803882161999411294074041079912396071509) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d99d8123c387a51d
  have hBridge9 : q11EdgeS002G029082P08AtanSeries.hi = N3.frac (-1543557867220820612643312252838088088799678419613031409048048280401264074997753576094004719760375111115692704198911313135437592815900755871372162522539) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a18c8bdfea0a427
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (-1543557867238743044488300496043879794340011943077621656582747690080446611563056739578472732580704928377381577160803882161999411294074041079912396071509 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (312846862788909671584877949758729226123133949674933818666173974278361993226658801679002381022716941897950097948774228308141651095597520803388198046701630869610094523 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G029082P08AtanSeries.lo) = N3.frac (312846862788909671584877949758729226123133949674933818666173974278361993226658801679002381022716941897950097948774228308141651095597520803388198046701630869610094523) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (-1543557867220820612643312252838088088799678419613031409048048280401264074997753576094004719760375111115692704198911313135437592815900755871372162522539 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (312846862790618887882444480363763306858715320219801076722319249803992768660559063820885718287571712367627852947952981533209116295695843892307826062867143301248131141 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G029082P08AtanSeries.hi) = N3.frac (312846862790618887882444480363763306858715320219801076722319249803992768660559063820885718287571712367627852947952981533209116295695843892307826062867143301248131141) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G029082P08AtanShifted.lo = N3.frac (312846862788909671584877949758729226123133949674933818666173974278361993226658801679002381022716941897950097948774228308141651095597520803388198046701630869610094523) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_731cbba55f2c7baf
  have hBridge21 : q11EdgeS002G029082P08AtanShifted.hi = N3.frac (312846862790618887882444480363763306858715320219801076722319249803992768660559063820885718287571712367627852947952981533209116295695843892307826062867143301248131141) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a196ec2965d099c
  have hInt22 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (312846862788909671584877949758729226123133949674933818666173974278361993226658801679002381022716941897950097948774228308141651095597520803388198046701630869610094523 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (312846862788909671584877949758729226123133949674933818666173974278361993226658801679002381022716941897950097948774228308141651095597520803388198046701630869610094523 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G029082P08AtanSeries.lo) = q11EdgeS002G029082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (312846862790618887882444480363763306858715320219801076722319249803992768660559063820885718287571712367627852947952981533209116295695843892307826062867143301248131141 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (312846862790618887882444480363763306858715320219801076722319249803992768660559063820885718287571712367627852947952981533209116295695843892307826062867143301248131141 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G029082P08AtanSeries.hi) = q11EdgeS002G029082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G029082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2d157c879cbb026b : q11EdgeS002G029082P08AtanPositive.lo = N3.frac (2636993754498844909555008462006764326494643443431650233549543781618056949643088452886261308856988652143481567683459415347371357804321817754478044001484016000264757179) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_885303cf82e57264 : q11EdgeS002G029082P08AtanPositive.hi = N3.frac (2636993754500554125861964626923295727613677274394254749634698512494672208616682273070767834555012248892427430883258828016942989945683746701325386631997387727550619717) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P08AtanPositive_exact : atanP q11EdgeS002G029082P08AtanMagnitude = q11EdgeS002G029082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082P08AtanMagnitude q11EdgeS002G029082P08AtanReduced q11EdgeS002G029082P08AtanShifted q11EdgeS002G029082P08AtanPositive
    q11EdgeS002G029082P08AtanReduced_exact q11EdgeS002G029082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P08AtanMagnitude = N3.frac (22392128572020384911) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (1 : Int) * 3765237321875000000 < (22392128572020384911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18626891250145384910 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082P08AtanShifted.lo = N3.frac (312846862788909671584877949758729226123133949674933818666173974278361993226658801679002381022716941897950097948774228308141651095597520803388198046701630869610094523) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_731cbba55f2c7baf
  have hBridge24 : q11EdgeS002G029082P08AtanShifted.hi = N3.frac (312846862790618887882444480363763306858715320219801076722319249803992768660559063820885718287571712367627852947952981533209116295695843892307826062867143301248131141) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a196ec2965d099c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) - (312846862790618887882444480363763306858715320219801076722319249803992768660559063820885718287571712367627852947952981533209116295695843892307826062867143301248131141 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (2636993754498844909555008462006764326494643443431650233549543781618056949643088452886261308856988652143481567683459415347371357804321817754478044001484016000264757179 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P08AtanShifted.hi) = N3.frac (2636993754498844909555008462006764326494643443431650233549543781618056949643088452886261308856988652143481567683459415347371357804321817754478044001484016000264757179) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) - (312846862788909671584877949758729226123133949674933818666173974278361993226658801679002381022716941897950097948774228308141651095597520803388198046701630869610094523 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (2636993754500554125861964626923295727613677274394254749634698512494672208616682273070767834555012248892427430883258828016942989945683746701325386631997387727550619717 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P08AtanShifted.lo) = N3.frac (2636993754500554125861964626923295727613677274394254749634698512494672208616682273070767834555012248892427430883258828016942989945683746701325386631997387727550619717) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082P08AtanPositive.lo = N3.frac (2636993754498844909555008462006764326494643443431650233549543781618056949643088452886261308856988652143481567683459415347371357804321817754478044001484016000264757179) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d157c879cbb026b
  have hBridge46 : q11EdgeS002G029082P08AtanPositive.hi = N3.frac (2636993754500554125861964626923295727613677274394254749634698512494672208616682273070767834555012248892427430883258828016942989945683746701325386631997387727550619717) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_885303cf82e57264
  have hInt47 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (2636993754498844909555008462006764326494643443431650233549543781618056949643088452886261308856988652143481567683459415347371357804321817754478044001484016000264757179 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (2636993754498844909555008462006764326494643443431650233549543781618056949643088452886261308856988652143481567683459415347371357804321817754478044001484016000264757179 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P08AtanShifted.hi) = q11EdgeS002G029082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (2636993754500554125861964626923295727613677274394254749634698512494672208616682273070767834555012248892427430883258828016942989945683746701325386631997387727550619717 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (2636993754500554125861964626923295727613677274394254749634698512494672208616682273070767834555012248892427430883258828016942989945683746701325386631997387727550619717 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P08AtanShifted.lo) = q11EdgeS002G029082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082P08AtanValue_exact : atanI q11EdgeS002G029082P08AtanArgument = q11EdgeS002G029082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082P08AtanArgument q11EdgeS002G029082P08AtanMagnitude q11EdgeS002G029082P08AtanPositive q11EdgeS002G029082P08AtanValue
    q11EdgeS002G029082P08AtanMagnitude_exact q11EdgeS002G029082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P08AtanArgument = N3.frac (22392128572020384911) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (0 : Int) * 3765237321875000000 ≤ (22392128572020384911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22392128572020384911 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P08AtanPositive.lo = N3.frac (2636993754498844909555008462006764326494643443431650233549543781618056949643088452886261308856988652143481567683459415347371357804321817754478044001484016000264757179) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d157c879cbb026b
  have hBridge10 : q11EdgeS002G029082P08AtanPositive.hi = N3.frac (2636993754500554125861964626923295727613677274394254749634698512494672208616682273070767834555012248892427430883258828016942989945683746701325386631997387727550619717) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_885303cf82e57264
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1543939411939 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) ≤ (2636993754498844909555008462006764326494643443431650233549543781618056949643088452886261308856988652143481567683459415347371357804321817754478044001484016000264757179 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1084693736224905089724406883100797178327451490330015950206574521968557476912184571579003399409667445569582905103301532899192545773552679595911216096732012847671803904 rfl
  have hInt13 : (2636993754498844909555008462006764326494643443431650233549543781618056949643088452886261308856988652143481567683459415347371357804321817754478044001484016000264757179 : Int) * 1099511627776 < ((1543939411939 : Int)+1) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 793233126074558986966085200446654427474439579866880757732137086556080209721580684274618240714464443331250483149419638686350377096019179533653967903267987152328196095 rfl
  have hBridge14 : (rdn q11EdgeS002G029082P08AtanPositive.lo) = N3.frac (1543939411939) 1099511627776 := root129_rdn_cert (1543939411939 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1543939411941 : Int)-1) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) < (2636993754500554125861964626923295727613677274394254749634698512494672208616682273070767834555012248892427430883258828016942989945683746701325386631997387727550619717 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1086070077808097172287658815760220990632080885450372417242313720779852021999434041253681246777223215581617657860043241695584656807355899522101106498987486476230459391 rfl
  have hInt17 : (2636993754500554125861964626923295727613677274394254749634698512494672208616682273070767834555012248892427430883258828016942989945683746701325386631997387727550619717 : Int) * 1099511627776 ≤ (1543939411941 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 791856784491366904402833267787230615169810184746524290696397887744785664634331214599940393346908673319215730392677929889958266062215959607464077501012513523769540608 rfl
  have hBridge18 : (rup q11EdgeS002G029082P08AtanPositive.hi) = N3.frac (1543939411941) 1099511627776 := root129_rup_cert (1543939411941 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082P08AtanValue.lo = N3.frac (1543939411939) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G029082P08AtanValue.hi = N3.frac (1543939411941) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1543939411939 : Int) * 1099511627776 = (1543939411939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082P08AtanPositive.lo) = q11EdgeS002G029082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1543939411941 : Int) * 1099511627776 = (1543939411941 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082P08AtanPositive.hi) = q11EdgeS002G029082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082P08 : EV := ⟨⟨((-388219207323 : Rat) / 549755813888), ((-388219207309 : Rat) / 549755813888)⟩, ⟨((315720212361 : Rat) / 2199023255552), ((39465026551 : Rat) / 274877906944)⟩, ⟨((1543939411939 : Rat) / 1099511627776), ((1543939411941 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G029082P08AtU_exact : edge q11EdgeS002G029082P08U q11EdgeS002G029082Y = q11EdgeS002G029082P08 := by
  refine q11Edge082_exact q11EdgeS002G029082P08U q11EdgeS002G029082Y q11EdgeS002G029082P08LogArgument q11EdgeS002G029082P08AtanArgument q11EdgeS002G029082P08LogValue q11EdgeS002G029082P08AtanValue q11EdgeS002G029082P08
    q11EdgeS002G029082P08LogArgument_exact q11EdgeS002G029082P08AtanArgument_exact q11EdgeS002G029082P08LogValue_exact q11EdgeS002G029082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P08U = N3.frac (22392128572020384911) (19669665174960445000) := rfl
  have hBridge5 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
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
  have hInt17 : 0 < (19669665174960445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19669665174960444999 rfl
  have hInt18 : (0 : Int) * 19669665174960445000 ≤ (22392128572020384911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22392128572020384911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082P08LogValue.lo = N3.frac (315720212361) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G029082P08LogValue.hi = N3.frac (39465026551) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (315720212361 : Int) * (2199023255552 : Int) = (315720212361 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.lo) = N3.frac (315720212361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (39465026551 : Int) * (274877906944 : Int) = (39465026551 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.hi) = N3.frac (39465026551) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082P08AtanValue.lo = N3.frac (1543939411939) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G029082P08AtanValue.hi = N3.frac (1543939411941) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((315720212361 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1883303043191 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1883303043191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (22392128572020384911 : Int) * (-1883303043191 : Int) * (43254051148659317436726640640000 : Int) = (-42171163883210132118173477691001 : Int) * 19669665174960445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.lo) - (1 : Rat))) = N3.frac (-42171163883210132118173477691001) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (1543939411939 : Int) * (540675639358241467959083008 : Int) = (145332457413661569021640625 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082P08AtanValue.lo) = N3.frac (145332457413661569021640625) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-42171163883210132118173477691001 : Int) * 540675639358241467959083008 + (145332457413661569021640625 : Int) * 43254051148659317436726640640000) * (43254051148659317436726640640000 : Int) = (-30544567290117206596442227691001 : Int) * 43254051148659317436726640640000 * 540675639358241467959083008 := rfl
  have hBridge57 : ((q11EdgeS002G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P08AtanValue.lo)) = N3.frac (-30544567290117206596442227691001) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((39465026551 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235412880393 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.hi) - (1 : Rat)) = N3.frac (-235412880393) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5406756393582414679590830080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (22392128572020384911 : Int) * (-235412880393 : Int) * (5406756393582414679590830080000 : Int) = (-5271395485269712759411064950023 : Int) * 19669665174960445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.hi) - (1 : Rat))) = N3.frac (-5271395485269712759411064950023) (5406756393582414679590830080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (1543939411941 : Int) * (540675639358241467959083008 : Int) = (145332457413849830887734375 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082P08AtanValue.hi) = N3.frac (145332457413849830887734375) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5406756393582414679590830080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5406756393582414679590830080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5271395485269712759411064950023 : Int) * 540675639358241467959083008 + (145332457413849830887734375 : Int) * 5406756393582414679590830080000) * (5406756393582414679590830080000 : Int) = (-3818070911131214450533721200023 : Int) * 5406756393582414679590830080000 * 540675639358241467959083008 := rfl
  have hBridge77 : ((q11EdgeS002G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P08AtanValue.hi)) = N3.frac (-3818070911131214450533721200023) (5406756393582414679590830080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43254051148659317436726640640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-776438414646 : Int) * 43254051148659317436726640640000 ≤ (-30544567290117206596442227691001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11700636248218775318823356596224 rfl
  have hInt80 : (-30544567290117206596442227691001 : Int) * 1099511627776 < ((-776438414646 : Int)+1) * 43254051148659317436726640640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31553414900440542117903284043775 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P08AtanValue.lo))) = N3.frac (-776438414646) 1099511627776 := root129_rdn_cert (-776438414646 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5406756393582414679590830080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-776438414618 : Int)-1) * 5406756393582414679590830080000 < (-3818070911131214450533721200023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2195001709271734309568120881151 rfl
  have hInt84 : (-3818070911131214450533721200023 : Int) * 1099511627776 ≤ (-776438414618 : Int) * 5406756393582414679590830080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3211754684310680370022709198848 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P08AtanValue.hi))) = N3.frac (-776438414618) 1099511627776 := root129_rup_cert (-776438414618 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082P08.g.lo = N3.frac (-388219207323) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-776438414646 : Int) * 549755813888 = (-388219207323 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P08AtanValue.lo))) = q11EdgeS002G029082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082P08.g.hi = N3.frac (-388219207309) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-776438414618 : Int) * 549755813888 = (-388219207309 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P08AtanValue.hi))) = q11EdgeS002G029082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082P08.l.lo = N3.frac (315720212361) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (315720212361 : Int) * 2199023255552 = (315720212361 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.lo) = q11EdgeS002G029082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082P08.l.hi = N3.frac (39465026551) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (39465026551 : Int) * 274877906944 = (39465026551 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P08LogValue.hi) = q11EdgeS002G029082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082P08.a.lo = N3.frac (1543939411939) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1543939411939 : Int) * 1099511627776 = (1543939411939 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G029082P08AtanValue.lo = q11EdgeS002G029082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082P08.a.hi = N3.frac (1543939411941) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1543939411941 : Int) * 1099511627776 = (1543939411941 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G029082P08AtanValue.hi = q11EdgeS002G029082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082P08_exact : edge (q11EdgeS002G029082X - pinnedEdge 8) q11EdgeS002G029082Y = q11EdgeS002G029082P08 := by
  rw [q11EdgeS002G029082P08U_exact]
  exact q11EdgeS002G029082P08AtU_exact

end Li2Lean.P0.Q11Data
end
