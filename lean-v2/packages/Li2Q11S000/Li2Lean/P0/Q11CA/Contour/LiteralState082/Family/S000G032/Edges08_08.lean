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
def q11EdgeS000G032082P08U : Rat := ((11019989057815667 : Rat) / 9542671415102500)
def q11EdgeS000G032082P08LogArgument : Rat := ((121736640360550280368992975654889 : Rat) / 91062577736614349865085506250000)
def q11EdgeS000G032082P08AtanArgument : Rat := ((11019989057815667 : Rat) / 544501171875000)
theorem q11EdgeS000G032082P08U_exact : q11EdgeS000G032082X - pinnedEdge 8 = q11EdgeS000G032082P08U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 32 - (40 : Int) * 2385667853775625) * (9542671415102500 : Int) = (11019989057815667 : Int) * 2385667853775625 * 32 := rfl
  have hBridge7 : (q11EdgeS000G032082X - pinnedEdge 8) = N3.frac (11019989057815667) (9542671415102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082P08U = N3.frac (11019989057815667) (9542671415102500) := rfl
  have hInt9 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11019989057815667 : Int) * 9542671415102500 = (11019989057815667 : Int) * 9542671415102500 := rfl
  have hBridge12 : (q11EdgeS000G032082X - pinnedEdge 8) = q11EdgeS000G032082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082P08LogArgument_exact : q11EdgeS000G032082P08U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082P08LogArgument := by
  have hBridge1 : q11EdgeS000G032082P08U = N3.frac (11019989057815667) (9542671415102500) := rfl
  have hInt2 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11019989057815667 : Int) * (11019989057815667 : Int) * (91062577736614349865085506250000 : Int) = (121440158834377032077977350654889 : Int) * 9542671415102500 * 9542671415102500 := rfl
  have hBridge6 : (q11EdgeS000G032082P08U * q11EdgeS000G032082P08U) = N3.frac (121440158834377032077977350654889) (91062577736614349865085506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08U ^ 2) = (q11EdgeS000G032082P08U * q11EdgeS000G032082P08U) := pow_two q11EdgeS000G032082P08U
  have hBridge8 : (q11EdgeS000G032082P08U ^ 2) = N3.frac (121440158834377032077977350654889) (91062577736614349865085506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((121440158834377032077977350654889 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 91062577736614349865085506250000) * (91062577736614349865085506250000 : Int) = (121736640360550280368992975654889 : Int) * 91062577736614349865085506250000 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082P08U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (121736640360550280368992975654889) (91062577736614349865085506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082P08LogArgument = N3.frac (121736640360550280368992975654889) (91062577736614349865085506250000) := rfl
  have hInt23 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121736640360550280368992975654889 : Int) * 91062577736614349865085506250000 = (121736640360550280368992975654889 : Int) * 91062577736614349865085506250000 := rfl
  have hBridge26 : ((q11EdgeS000G032082P08U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082P08AtanArgument_exact : q11EdgeS000G032082P08U / q11EdgeS000G032082Y = q11EdgeS000G032082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G032082P08U = N3.frac (11019989057815667) (9542671415102500) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544501171875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11019989057815667 : Int) * 3817068566041 * (544501171875000 : Int) = (11019989057815667 : Int) * 9542671415102500 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082P08U / q11EdgeS000G032082Y) = N3.frac (11019989057815667) (544501171875000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082P08AtanArgument = N3.frac (11019989057815667) (544501171875000) := rfl
  have hInt10 : (544501171875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (544501171875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11019989057815667 : Int) * 544501171875000 = (11019989057815667 : Int) * 544501171875000 := rfl
  have hBridge13 : (q11EdgeS000G032082P08U / q11EdgeS000G032082Y) = q11EdgeS000G032082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082P08LogK : Int := 1
def q11EdgeS000G032082P08LogDown : Rat := ((45933677879 : Rat) / 68719476736)
def q11EdgeS000G032082P08LogUp : Rat := ((734938846065 : Rat) / 1099511627776)
def q11EdgeS000G032082P08LogY : Rat := ((-22785798857 : Rat) / 114653154615)
theorem q11EdgeS000G032082P08LogK_exact : logRed q11EdgeS000G032082P08LogArgument = q11EdgeS000G032082P08LogK := by
  have hBridge1 : q11EdgeS000G032082P08LogArgument = N3.frac (121736640360550280368992975654889) (91062577736614349865085506250000) := rfl
  have hInt2 : (91062577736614349865085506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (26013326077616449737921839704009 : Int) * 121736640360550280368992975654889 + (-34775810217584298937429329812511 : Int) * 91062577736614349865085506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082P08LogArgument.num = (121736640360550280368992975654889 : Int) ∧ q11EdgeS000G032082P08LogArgument.den = (91062577736614349865085506250000 : Nat) := N3.canonical hInt2 (26013326077616449737921839704009) (-34775810217584298937429329812511) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 106 ≤ 121736640360550280368992975654889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (121736640360550280368992975654889 : Nat) < 2 ^ (106 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 121736640360550280368992975654889 = 106 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 106 ≤ 91062577736614349865085506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (91062577736614349865085506250000 : Nat) < 2 ^ (106 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 91062577736614349865085506250000 = 106 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121736640360550280368992975654889 : Int) * 1 * (91062577736614349865085506250000 : Int) = (121736640360550280368992975654889 : Int) * 91062577736614349865085506250000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082P08LogArgument / pow2z (0 : Int)) = N3.frac (121736640360550280368992975654889) (91062577736614349865085506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (91062577736614349865085506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91062577736614349865085506249999 rfl
  have hInt41 : (4 : Int) * 91062577736614349865085506250000 < (121736640360550280368992975654889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959610135193441646636901964666 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G032082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (106 : Int) - 106 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G032082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 121736640360550280368992975654889 : Int) - (Nat.log2 91062577736614349865085506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G032082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G032082P08LogDown_exact : rdn (q11EdgeS000G032082P08LogArgument / pow2z q11EdgeS000G032082P08LogK) = q11EdgeS000G032082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G032082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P08LogArgument = N3.frac (121736640360550280368992975654889) (91062577736614349865085506250000) := rfl
  have hInt10 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (182125155473228699730171012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121736640360550280368992975654889 : Int) * 1 * (182125155473228699730171012500000 : Int) = (121736640360550280368992975654889 : Int) * 91062577736614349865085506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P08LogArgument / pow2z q11EdgeS000G032082P08LogK) = N3.frac (121736640360550280368992975654889) (182125155473228699730171012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (182125155473228699730171012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734938846064 : Int) * 182125155473228699730171012500000 ≤ (121736640360550280368992975654889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88843879545612488084424202596864 rfl
  have hInt18 : (121736640360550280368992975654889 : Int) * 1099511627776 < ((734938846064 : Int)+1) * 182125155473228699730171012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93281275927616211645746809903135 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082P08LogArgument / pow2z q11EdgeS000G032082P08LogK)) = N3.frac (734938846064) 1099511627776 := root129_rdn_cert (734938846064 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P08LogDown = N3.frac (45933677879) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734938846064 : Int) * 68719476736 = (45933677879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082P08LogArgument / pow2z q11EdgeS000G032082P08LogK)) = q11EdgeS000G032082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P08LogUp_exact : rup (q11EdgeS000G032082P08LogArgument / pow2z q11EdgeS000G032082P08LogK) = q11EdgeS000G032082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G032082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P08LogArgument = N3.frac (121736640360550280368992975654889) (91062577736614349865085506250000) := rfl
  have hInt10 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (182125155473228699730171012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121736640360550280368992975654889 : Int) * 1 * (182125155473228699730171012500000 : Int) = (121736640360550280368992975654889 : Int) * 91062577736614349865085506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P08LogArgument / pow2z q11EdgeS000G032082P08LogK) = N3.frac (121736640360550280368992975654889) (182125155473228699730171012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (182125155473228699730171012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734938846065 : Int)-1) * 182125155473228699730171012500000 < (121736640360550280368992975654889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88843879545612488084424202596863 rfl
  have hInt18 : (121736640360550280368992975654889 : Int) * 1099511627776 ≤ (734938846065 : Int) * 182125155473228699730171012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93281275927616211645746809903136 rfl
  have hBridge19 : (rup (q11EdgeS000G032082P08LogArgument / pow2z q11EdgeS000G032082P08LogK)) = N3.frac (734938846065) 1099511627776 := root129_rup_cert (734938846065 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P08LogUp = N3.frac (734938846065) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734938846065 : Int) * 1099511627776 = (734938846065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082P08LogArgument / pow2z q11EdgeS000G032082P08LogK)) = q11EdgeS000G032082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P08LogY_exact : logCoordinate q11EdgeS000G032082P08LogDown = q11EdgeS000G032082P08LogY := by
  have hBridge1 : q11EdgeS000G032082P08LogDown = N3.frac (45933677879) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45933677879 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-22785798857 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082P08LogDown - (1 : Rat)) = N3.frac (-22785798857) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((45933677879 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (114653154615 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082P08LogDown + (1 : Rat)) = N3.frac (114653154615) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-22785798857 : Int) * 68719476736 * (114653154615 : Int) = (-22785798857 : Int) * 68719476736 * (114653154615 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082P08LogDown - (1 : Rat)) / (q11EdgeS000G032082P08LogDown + (1 : Rat))) = N3.frac (-22785798857) (114653154615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082P08LogDown = ((q11EdgeS000G032082P08LogDown - (1 : Rat)) / (q11EdgeS000G032082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082P08LogDown = N3.frac (-22785798857) (114653154615) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt23 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-22785798857 : Int) * 114653154615 = (-22785798857 : Int) * 114653154615 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082P08LogDown = q11EdgeS000G032082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082P08LogH0 : Rat := ((3403504063415730990783075545169388560899283267552014260718238877930458338909030955780719256576691577353282121852 : Rat) / 3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125)
def q11EdgeS000G032082P08LogH1 : Rat := ((87232700419202218095933555083958318037525039125743981579295712129480884285694159403649623 : Rat) / 255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125)
def q11EdgeS000G032082P08LogH2 : Rat := ((3999949413351447365740872112887342909269176542131670995815625565152 : Rat) / 19434092579592621052033732468040843862865646001512390593821723703125)
def q11EdgeS000G032082P08LogH3 : Rat := ((217897733892360681618052610843635749134833823 : Rat) / 1478401008378220778610533533378451027034733125)
def q11EdgeS000G032082P08LogH4 : Rat := ((1842858495812926127636 : Rat) / 16066533832764672642275)
def q11EdgeS000G032082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P08LogP1 : Rat := ((519192629551662506449 : Rat) / 13145345863171095798225)
def q11EdgeS000G032082P08LogP2 : Rat := ((269560986580769855392303049863592966589601 : Rat) / 172800117862389441655776646758520249913150625)
def q11EdgeS000G032082P08LogP3 : Rat := ((139954077447410311563092399633138102379900830752575803198836849 : Rat) / 2271517314497838824263683015745033698257023558618331368109032640625)
def q11EdgeS000G032082P08LogP4 : Rat := ((72663125486397986054546878796471167077690802715973544077614019929925709040761339201 : Rat) / 29859880733255682579081305650842132931635826730659829482709635838915980732855313937890625)
def q11EdgeS000G032082P08LogP5 : Rat := ((37726159192725396052210056649681300747595631677665803581432545029706654677687403853117849319841539007249 : Rat) / 392518459671684893641127290891821297276481114613863795880312577111617315710985706493213366711870739557119140625)
def q11EdgeS000G032082P08LogP6 : Rat := ((19587143794155723590366035005725376064491307347108172826466118697643079810012701129392929479721083499743751643865586520248801 : Rat) / 5159790910063473614040562038289403571212652124168557846444740117488637717263989890054997500536213845750733715180505366721660400390625)
theorem q11EdgeS000G032082P08LogH6_exact : hsum (q11EdgeS000G032082P08LogY ^ 2) 6 0 = q11EdgeS000G032082P08LogH6 := by
  have hBridge1 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt2 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge6 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge8 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082P08LogH5_exact : hsum (q11EdgeS000G032082P08LogY ^ 2) 5 1 = q11EdgeS000G032082P08LogH5 := by
  have hBridge1 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt2 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge6 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge8 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (519192629551662506449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13145345863171095798225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH6)) = q11EdgeS000G032082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P08LogY ^ 2) 5 0 q11EdgeS000G032082P08LogH6 q11EdgeS000G032082P08LogH5 q11EdgeS000G032082P08LogH6_exact hBridge32
theorem q11EdgeS000G032082P08LogH4_exact : hsum (q11EdgeS000G032082P08LogY ^ 2) 4 2 = q11EdgeS000G032082P08LogH4 := by
  have hBridge1 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt2 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge6 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge8 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P08LogH4 = N3.frac (1842858495812926127636) (16066533832764672642275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144598804494882053780475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (519192629551662506449 : Int) * (1 : Int) * (144598804494882053780475 : Int) = (519192629551662506449 : Int) * 13145345863171095798225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH5) = N3.frac (519192629551662506449) (144598804494882053780475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144598804494882053780475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16066533832764672642275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144598804494882053780475 + (519192629551662506449 : Int) * 9) * (16066533832764672642275 : Int) = (1842858495812926127636 : Int) * 9 * 144598804494882053780475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH5)) = N3.frac (1842858495812926127636) (16066533832764672642275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16066533832764672642275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16066533832764672642275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1842858495812926127636 : Int) * 16066533832764672642275 = (1842858495812926127636 : Int) * 16066533832764672642275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH5)) = q11EdgeS000G032082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P08LogY ^ 2) 4 1 q11EdgeS000G032082P08LogH5 q11EdgeS000G032082P08LogH4 q11EdgeS000G032082P08LogH5_exact hBridge32
theorem q11EdgeS000G032082P08LogH3_exact : hsum (q11EdgeS000G032082P08LogY ^ 2) 3 3 = q11EdgeS000G032082P08LogH3 := by
  have hBridge1 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt2 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge6 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge8 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P08LogH3 = N3.frac (217897733892360681618052610843635749134833823) (1478401008378220778610533533378451027034733125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P08LogH4 = N3.frac (1842858495812926127636) (16066533832764672642275) := rfl
  have hInt19 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16066533832764672642275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211200144054031539801504790482635861004961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (519192629551662506449 : Int) * (1842858495812926127636 : Int) * (211200144054031539801504790482635861004961875 : Int) = (956798548332734545221117194428555447124564 : Int) * 13145345863171095798225 * 16066533832764672642275 := rfl
  have hBridge23 : ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH4) = N3.frac (956798548332734545221117194428555447124564) (211200144054031539801504790482635861004961875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211200144054031539801504790482635861004961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1478401008378220778610533533378451027034733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 211200144054031539801504790482635861004961875 + (956798548332734545221117194428555447124564 : Int) * 7) * (1478401008378220778610533533378451027034733125 : Int) = (217897733892360681618052610843635749134833823 : Int) * 7 * 211200144054031539801504790482635861004961875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH4)) = N3.frac (217897733892360681618052610843635749134833823) (1478401008378220778610533533378451027034733125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1478401008378220778610533533378451027034733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1478401008378220778610533533378451027034733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (217897733892360681618052610843635749134833823 : Int) * 1478401008378220778610533533378451027034733125 = (217897733892360681618052610843635749134833823 : Int) * 1478401008378220778610533533378451027034733125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH4)) = q11EdgeS000G032082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P08LogY ^ 2) 3 2 q11EdgeS000G032082P08LogH4 q11EdgeS000G032082P08LogH3 q11EdgeS000G032082P08LogH4_exact hBridge32
theorem q11EdgeS000G032082P08LogH2_exact : hsum (q11EdgeS000G032082P08LogY ^ 2) 2 4 = q11EdgeS000G032082P08LogH2 := by
  have hBridge1 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt2 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge6 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge8 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P08LogH2 = N3.frac (3999949413351447365740872112887342909269176542131670995815625565152) (19434092579592621052033732468040843862865646001512390593821723703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P08LogH3 = N3.frac (217897733892360681618052610843635749134833823) (1478401008378220778610533533378451027034733125) := rfl
  have hInt19 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1478401008378220778610533533378451027034733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19434092579592621052033732468040843862865646001512390593821723703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (519192629551662506449 : Int) * (217897733892360681618052610843635749134833823 : Int) * (19434092579592621052033732468040843862865646001512390593821723703125 : Int) = (113130897432923155334125619279174136696047341829192877051280824527 : Int) * 13145345863171095798225 * 1478401008378220778610533533378451027034733125 := rfl
  have hBridge23 : ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH3) = N3.frac (113130897432923155334125619279174136696047341829192877051280824527) (19434092579592621052033732468040843862865646001512390593821723703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19434092579592621052033732468040843862865646001512390593821723703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19434092579592621052033732468040843862865646001512390593821723703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19434092579592621052033732468040843862865646001512390593821723703125 + (113130897432923155334125619279174136696047341829192877051280824527 : Int) * 5) * (19434092579592621052033732468040843862865646001512390593821723703125 : Int) = (3999949413351447365740872112887342909269176542131670995815625565152 : Int) * 5 * 19434092579592621052033732468040843862865646001512390593821723703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH3)) = N3.frac (3999949413351447365740872112887342909269176542131670995815625565152) (19434092579592621052033732468040843862865646001512390593821723703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19434092579592621052033732468040843862865646001512390593821723703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19434092579592621052033732468040843862865646001512390593821723703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3999949413351447365740872112887342909269176542131670995815625565152 : Int) * 19434092579592621052033732468040843862865646001512390593821723703125 = (3999949413351447365740872112887342909269176542131670995815625565152 : Int) * 19434092579592621052033732468040843862865646001512390593821723703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH3)) = q11EdgeS000G032082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P08LogY ^ 2) 2 3 q11EdgeS000G032082P08LogH3 q11EdgeS000G032082P08LogH2 q11EdgeS000G032082P08LogH3_exact hBridge32
theorem q11EdgeS000G032082P08LogH1_exact : hsum (q11EdgeS000G032082P08LogY ^ 2) 1 5 = q11EdgeS000G032082P08LogH1 := by
  have hBridge1 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt2 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge6 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge8 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P08LogH1 = N3.frac (87232700419202218095933555083958318037525039125743981579295712129480884285694159403649623) (255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P08LogH2 = N3.frac (3999949413351447365740872112887342909269176542131670995815625565152) (19434092579592621052033732468040843862865646001512390593821723703125) := rfl
  have hInt19 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19434092579592621052033732468040843862865646001512390593821723703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (519192629551662506449 : Int) * (3999949413351447365740872112887342909269176542131670995815625565152 : Int) * (255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125 : Int) = (2076744253991567777812794524149272269526570301269653054531195107387161454958634469665248 : Int) * 13145345863171095798225 * 19434092579592621052033732468040843862865646001512390593821723703125 := rfl
  have hBridge23 : ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH2) = N3.frac (2076744253991567777812794524149272269526570301269653054531195107387161454958634469665248) (255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125 + (2076744253991567777812794524149272269526570301269653054531195107387161454958634469665248 : Int) * 3) * (255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125 : Int) = (87232700419202218095933555083958318037525039125743981579295712129480884285694159403649623 : Int) * 3 * 255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH2)) = N3.frac (87232700419202218095933555083958318037525039125743981579295712129480884285694159403649623) (255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87232700419202218095933555083958318037525039125743981579295712129480884285694159403649623 : Int) * 255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125 = (87232700419202218095933555083958318037525039125743981579295712129480884285694159403649623 : Int) * 255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH2)) = q11EdgeS000G032082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P08LogY ^ 2) 1 4 q11EdgeS000G032082P08LogH2 q11EdgeS000G032082P08LogH1 q11EdgeS000G032082P08LogH2_exact hBridge32
theorem q11EdgeS000G032082P08LogH0_exact : hsum (q11EdgeS000G032082P08LogY ^ 2) 0 6 = q11EdgeS000G032082P08LogH0 := by
  have hBridge1 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt2 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge6 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge8 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P08LogH0 = N3.frac (3403504063415730990783075545169388560899283267552014260718238877930458338909030955780719256576691577353282121852) (3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P08LogH1 = N3.frac (87232700419202218095933555083958318037525039125743981579295712129480884285694159403649623) (255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125) := rfl
  have hInt19 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (519192629551662506449 : Int) * (87232700419202218095933555083958318037525039125743981579295712129480884285694159403649623 : Int) * (3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125 : Int) = (45290575113538011853430945317139684200500398077846229297786829308843526715042133561004896930686361142373918727 : Int) * 13145345863171095798225 * 255467868495631950954362281679427137303995406473422985574293551066281168492206574801953125 := rfl
  have hBridge23 : ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH1) = N3.frac (45290575113538011853430945317139684200500398077846229297786829308843526715042133561004896930686361142373918727) (3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125 + (45290575113538011853430945317139684200500398077846229297786829308843526715042133561004896930686361142373918727 : Int) * 1) * (3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125 : Int) = (3403504063415730990783075545169388560899283267552014260718238877930458338909030955780719256576691577353282121852 : Int) * 1 * 3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH1)) = N3.frac (3403504063415730990783075545169388560899283267552014260718238877930458338909030955780719256576691577353282121852) (3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3403504063415730990783075545169388560899283267552014260718238877930458338909030955780719256576691577353282121852 : Int) * 3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125 = (3403504063415730990783075545169388560899283267552014260718238877930458338909030955780719256576691577353282121852 : Int) * 3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P08LogY ^ 2) * q11EdgeS000G032082P08LogH1)) = q11EdgeS000G032082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P08LogY ^ 2) 0 5 q11EdgeS000G032082P08LogH1 q11EdgeS000G032082P08LogH0 q11EdgeS000G032082P08LogH1_exact hBridge32
theorem q11EdgeS000G032082P08LogP0_exact : (q11EdgeS000G032082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P08LogP0 := by
  have hBridge1 : q11EdgeS000G032082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082P08LogP1_exact : (q11EdgeS000G032082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P08LogP1 := by
  have hBridge1 : q11EdgeS000G032082P08LogP1 = N3.frac (519192629551662506449) (13145345863171095798225) := rfl
  have hBridge2 : q11EdgeS000G032082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt4 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge8 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge10 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (519192629551662506449 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 1 * 13145345863171095798225 := rfl
  have hBridge15 : (q11EdgeS000G032082P08LogP0 * (q11EdgeS000G032082P08LogY ^ 2)) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (519192629551662506449 : Int) * 13145345863171095798225 = (519192629551662506449 : Int) * 13145345863171095798225 := rfl
  have hBridge19 : (q11EdgeS000G032082P08LogP0 * (q11EdgeS000G032082P08LogY ^ 2)) = q11EdgeS000G032082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P08LogY ^ 2) 0 q11EdgeS000G032082P08LogP0 q11EdgeS000G032082P08LogP1 q11EdgeS000G032082P08LogP0_exact hBridge19
theorem q11EdgeS000G032082P08LogP2_exact : (q11EdgeS000G032082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P08LogP2 := by
  have hBridge1 : q11EdgeS000G032082P08LogP2 = N3.frac (269560986580769855392303049863592966589601) (172800117862389441655776646758520249913150625) := rfl
  have hBridge2 : q11EdgeS000G032082P08LogP1 = N3.frac (519192629551662506449) (13145345863171095798225) := rfl
  have hBridge3 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt4 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge8 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge10 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge9.trans hBridge8
  have hInt11 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172800117862389441655776646758520249913150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (519192629551662506449 : Int) * (519192629551662506449 : Int) * (172800117862389441655776646758520249913150625 : Int) = (269560986580769855392303049863592966589601 : Int) * 13145345863171095798225 * 13145345863171095798225 := rfl
  have hBridge15 : (q11EdgeS000G032082P08LogP1 * (q11EdgeS000G032082P08LogY ^ 2)) = N3.frac (269560986580769855392303049863592966589601) (172800117862389441655776646758520249913150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (172800117862389441655776646758520249913150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (172800117862389441655776646758520249913150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (269560986580769855392303049863592966589601 : Int) * 172800117862389441655776646758520249913150625 = (269560986580769855392303049863592966589601 : Int) * 172800117862389441655776646758520249913150625 := rfl
  have hBridge19 : (q11EdgeS000G032082P08LogP1 * (q11EdgeS000G032082P08LogY ^ 2)) = q11EdgeS000G032082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P08LogY ^ 2) 1 q11EdgeS000G032082P08LogP1 q11EdgeS000G032082P08LogP2 q11EdgeS000G032082P08LogP1_exact hBridge19
theorem q11EdgeS000G032082P08LogP3_exact : (q11EdgeS000G032082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P08LogP3 := by
  have hBridge1 : q11EdgeS000G032082P08LogP3 = N3.frac (139954077447410311563092399633138102379900830752575803198836849) (2271517314497838824263683015745033698257023558618331368109032640625) := rfl
  have hBridge2 : q11EdgeS000G032082P08LogP2 = N3.frac (269560986580769855392303049863592966589601) (172800117862389441655776646758520249913150625) := rfl
  have hBridge3 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt4 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge8 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge10 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge9.trans hBridge8
  have hInt11 : (172800117862389441655776646758520249913150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2271517314497838824263683015745033698257023558618331368109032640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (269560986580769855392303049863592966589601 : Int) * (519192629551662506449 : Int) * (2271517314497838824263683015745033698257023558618331368109032640625 : Int) = (139954077447410311563092399633138102379900830752575803198836849 : Int) * 172800117862389441655776646758520249913150625 * 13145345863171095798225 := rfl
  have hBridge15 : (q11EdgeS000G032082P08LogP2 * (q11EdgeS000G032082P08LogY ^ 2)) = N3.frac (139954077447410311563092399633138102379900830752575803198836849) (2271517314497838824263683015745033698257023558618331368109032640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2271517314497838824263683015745033698257023558618331368109032640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2271517314497838824263683015745033698257023558618331368109032640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139954077447410311563092399633138102379900830752575803198836849 : Int) * 2271517314497838824263683015745033698257023558618331368109032640625 = (139954077447410311563092399633138102379900830752575803198836849 : Int) * 2271517314497838824263683015745033698257023558618331368109032640625 := rfl
  have hBridge19 : (q11EdgeS000G032082P08LogP2 * (q11EdgeS000G032082P08LogY ^ 2)) = q11EdgeS000G032082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P08LogY ^ 2) 2 q11EdgeS000G032082P08LogP2 q11EdgeS000G032082P08LogP3 q11EdgeS000G032082P08LogP2_exact hBridge19
theorem q11EdgeS000G032082P08LogP4_exact : (q11EdgeS000G032082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P08LogP4 := by
  have hBridge1 : q11EdgeS000G032082P08LogP4 = N3.frac (72663125486397986054546878796471167077690802715973544077614019929925709040761339201) (29859880733255682579081305650842132931635826730659829482709635838915980732855313937890625) := rfl
  have hBridge2 : q11EdgeS000G032082P08LogP3 = N3.frac (139954077447410311563092399633138102379900830752575803198836849) (2271517314497838824263683015745033698257023558618331368109032640625) := rfl
  have hBridge3 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt4 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge8 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge10 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge9.trans hBridge8
  have hInt11 : (2271517314497838824263683015745033698257023558618331368109032640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29859880733255682579081305650842132931635826730659829482709635838915980732855313937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139954077447410311563092399633138102379900830752575803198836849 : Int) * (519192629551662506449 : Int) * (29859880733255682579081305650842132931635826730659829482709635838915980732855313937890625 : Int) = (72663125486397986054546878796471167077690802715973544077614019929925709040761339201 : Int) * 2271517314497838824263683015745033698257023558618331368109032640625 * 13145345863171095798225 := rfl
  have hBridge15 : (q11EdgeS000G032082P08LogP3 * (q11EdgeS000G032082P08LogY ^ 2)) = N3.frac (72663125486397986054546878796471167077690802715973544077614019929925709040761339201) (29859880733255682579081305650842132931635826730659829482709635838915980732855313937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29859880733255682579081305650842132931635826730659829482709635838915980732855313937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29859880733255682579081305650842132931635826730659829482709635838915980732855313937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72663125486397986054546878796471167077690802715973544077614019929925709040761339201 : Int) * 29859880733255682579081305650842132931635826730659829482709635838915980732855313937890625 = (72663125486397986054546878796471167077690802715973544077614019929925709040761339201 : Int) * 29859880733255682579081305650842132931635826730659829482709635838915980732855313937890625 := rfl
  have hBridge19 : (q11EdgeS000G032082P08LogP3 * (q11EdgeS000G032082P08LogY ^ 2)) = q11EdgeS000G032082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P08LogY ^ 2) 3 q11EdgeS000G032082P08LogP3 q11EdgeS000G032082P08LogP4 q11EdgeS000G032082P08LogP3_exact hBridge19
theorem q11EdgeS000G032082P08LogP5_exact : (q11EdgeS000G032082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P08LogP5 := by
  have hBridge1 : q11EdgeS000G032082P08LogP5 = N3.frac (37726159192725396052210056649681300747595631677665803581432545029706654677687403853117849319841539007249) (392518459671684893641127290891821297276481114613863795880312577111617315710985706493213366711870739557119140625) := rfl
  have hBridge2 : q11EdgeS000G032082P08LogP4 = N3.frac (72663125486397986054546878796471167077690802715973544077614019929925709040761339201) (29859880733255682579081305650842132931635826730659829482709635838915980732855313937890625) := rfl
  have hBridge3 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt4 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge8 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge10 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge9.trans hBridge8
  have hInt11 : (29859880733255682579081305650842132931635826730659829482709635838915980732855313937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (392518459671684893641127290891821297276481114613863795880312577111617315710985706493213366711870739557119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72663125486397986054546878796471167077690802715973544077614019929925709040761339201 : Int) * (519192629551662506449 : Int) * (392518459671684893641127290891821297276481114613863795880312577111617315710985706493213366711870739557119140625 : Int) = (37726159192725396052210056649681300747595631677665803581432545029706654677687403853117849319841539007249 : Int) * 29859880733255682579081305650842132931635826730659829482709635838915980732855313937890625 * 13145345863171095798225 := rfl
  have hBridge15 : (q11EdgeS000G032082P08LogP4 * (q11EdgeS000G032082P08LogY ^ 2)) = N3.frac (37726159192725396052210056649681300747595631677665803581432545029706654677687403853117849319841539007249) (392518459671684893641127290891821297276481114613863795880312577111617315710985706493213366711870739557119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (392518459671684893641127290891821297276481114613863795880312577111617315710985706493213366711870739557119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (392518459671684893641127290891821297276481114613863795880312577111617315710985706493213366711870739557119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37726159192725396052210056649681300747595631677665803581432545029706654677687403853117849319841539007249 : Int) * 392518459671684893641127290891821297276481114613863795880312577111617315710985706493213366711870739557119140625 = (37726159192725396052210056649681300747595631677665803581432545029706654677687403853117849319841539007249 : Int) * 392518459671684893641127290891821297276481114613863795880312577111617315710985706493213366711870739557119140625 := rfl
  have hBridge19 : (q11EdgeS000G032082P08LogP4 * (q11EdgeS000G032082P08LogY ^ 2)) = q11EdgeS000G032082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P08LogY ^ 2) 4 q11EdgeS000G032082P08LogP4 q11EdgeS000G032082P08LogP5 q11EdgeS000G032082P08LogP4_exact hBridge19
theorem q11EdgeS000G032082P08LogP6_exact : (q11EdgeS000G032082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P08LogP6 := by
  have hBridge1 : q11EdgeS000G032082P08LogP6 = N3.frac (19587143794155723590366035005725376064491307347108172826466118697643079810012701129392929479721083499743751643865586520248801) (5159790910063473614040562038289403571212652124168557846444740117488637717263989890054997500536213845750733715180505366721660400390625) := rfl
  have hBridge2 : q11EdgeS000G032082P08LogP5 = N3.frac (37726159192725396052210056649681300747595631677665803581432545029706654677687403853117849319841539007249) (392518459671684893641127290891821297276481114613863795880312577111617315710985706493213366711870739557119140625) := rfl
  have hBridge3 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hInt4 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge8 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge10 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge9.trans hBridge8
  have hInt11 : (392518459671684893641127290891821297276481114613863795880312577111617315710985706493213366711870739557119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5159790910063473614040562038289403571212652124168557846444740117488637717263989890054997500536213845750733715180505366721660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37726159192725396052210056649681300747595631677665803581432545029706654677687403853117849319841539007249 : Int) * (519192629551662506449 : Int) * (5159790910063473614040562038289403571212652124168557846444740117488637717263989890054997500536213845750733715180505366721660400390625 : Int) = (19587143794155723590366035005725376064491307347108172826466118697643079810012701129392929479721083499743751643865586520248801 : Int) * 392518459671684893641127290891821297276481114613863795880312577111617315710985706493213366711870739557119140625 * 13145345863171095798225 := rfl
  have hBridge15 : (q11EdgeS000G032082P08LogP5 * (q11EdgeS000G032082P08LogY ^ 2)) = N3.frac (19587143794155723590366035005725376064491307347108172826466118697643079810012701129392929479721083499743751643865586520248801) (5159790910063473614040562038289403571212652124168557846444740117488637717263989890054997500536213845750733715180505366721660400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5159790910063473614040562038289403571212652124168557846444740117488637717263989890054997500536213845750733715180505366721660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5159790910063473614040562038289403571212652124168557846444740117488637717263989890054997500536213845750733715180505366721660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19587143794155723590366035005725376064491307347108172826466118697643079810012701129392929479721083499743751643865586520248801 : Int) * 5159790910063473614040562038289403571212652124168557846444740117488637717263989890054997500536213845750733715180505366721660400390625 = (19587143794155723590366035005725376064491307347108172826466118697643079810012701129392929479721083499743751643865586520248801 : Int) * 5159790910063473614040562038289403571212652124168557846444740117488637717263989890054997500536213845750733715180505366721660400390625 := rfl
  have hBridge19 : (q11EdgeS000G032082P08LogP5 * (q11EdgeS000G032082P08LogY ^ 2)) = q11EdgeS000G032082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P08LogY ^ 2) 5 q11EdgeS000G032082P08LogP5 q11EdgeS000G032082P08LogP6 q11EdgeS000G032082P08LogP5_exact hBridge19
def q11EdgeS000G032082P08LogPositive : QI := ⟨((79800653651 : Rat) / 274877906944), ((319202618061 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082P08LogPositive_exact : logPos q11EdgeS000G032082P08LogArgument q11EdgeS000G032082P08LogK = q11EdgeS000G032082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082P08LogArgument q11EdgeS000G032082P08LogK q11EdgeS000G032082P08LogDown q11EdgeS000G032082P08LogUp q11EdgeS000G032082P08LogY q11EdgeS000G032082P08LogH0 q11EdgeS000G032082P08LogP6 q11EdgeS000G032082P08LogPositive
    q11EdgeS000G032082P08LogDown_exact q11EdgeS000G032082P08LogUp_exact q11EdgeS000G032082P08LogY_exact q11EdgeS000G032082P08LogH0_exact q11EdgeS000G032082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P08LogDown = N3.frac (45933677879) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G032082P08LogUp = N3.frac (734938846065) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082P08LogY = N3.frac (-22785798857) (114653154615) := rfl
  have hBridge7 : q11EdgeS000G032082P08LogH0 = N3.frac (3403504063415730990783075545169388560899283267552014260718238877930458338909030955780719256576691577353282121852) (3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125) := rfl
  have hBridge8 : q11EdgeS000G032082P08LogP6 = N3.frac (19587143794155723590366035005725376064491307347108172826466118697643079810012701129392929479721083499743751643865586520248801) (5159790910063473614040562038289403571212652124168557846444740117488637717263989890054997500536213845750733715180505366721660400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (45933677879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45933677878 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (114653154615 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114653154614 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-22785798857 : Int) * 1 < (0 : Int) * 114653154615 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22785798856 rfl
  have hBridge16 : q11EdgeS000G032082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G032082P08LogY) = N3.frac (22785798857) (114653154615) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-22785798857) (114653154615))
  have hInt18 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-22785798857 : Int) * (3403504063415730990783075545169388560899283267552014260718238877930458338909030955780719256576691577353282121852 : Int) * (385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875 : Int) = (-77551558997973018725604480292065305742327763569905911729921347423800800144199516179205930379143068676097942857293836323164 : Int) * 114653154615 * 3358213488302192978929644599852248876698782869474168031420452048621614812193988822219714359646005216210908203125 := rfl
  have hBridge22 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogH0) = N3.frac (-77551558997973018725604480292065305742327763569905911729921347423800800144199516179205930379143068676097942857293836323164) (385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77551558997973018725604480292065305742327763569905911729921347423800800144199516179205930379143068676097942857293836323164 : Int) * (385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875 : Int) = (-155103117995946037451208960584130611484655527139811823459842694847601600288399032358411860758286137352195885714587672646328 : Int) * 1 * 385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogH0)) = N3.frac (-155103117995946037451208960584130611484655527139811823459842694847601600288399032358411860758286137352195885714587672646328) (385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5159790910063473614040562038289403571212652124168557846444740117488637717263989890054997500536213845750733715180505366721660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (591586304992578999734565394257494537766377367036505841090000216743918045703188887636272479282417071463562633396283854444575805555509134521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22785798857 : Int) * (19587143794155723590366035005725376064491307347108172826466118697643079810012701129392929479721083499743751643865586520248801 : Int) * (591586304992578999734565394257494537766377367036505841090000216743918045703188887636272479282417071463562633396283854444575805555509134521484375 : Int) = (446308718676768129865370336645079262386181189236173106644650146769982016528947182549604021642910269087262735999684352394719737181420457 : Int) * 114653154615 * 5159790910063473614040562038289403571212652124168557846444740117488637717263989890054997500536213845750733715180505366721660400390625 := rfl
  have hBridge32 : ((-q11EdgeS000G032082P08LogY) * q11EdgeS000G032082P08LogP6) = N3.frac (446308718676768129865370336645079262386181189236173106644650146769982016528947182549604021642910269087262735999684352394719737181420457) (591586304992578999734565394257494537766377367036505841090000216743918045703188887636272479282417071463562633396283854444575805555509134521484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (114653154615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-22785798857 : Int) * (-22785798857 : Int) * (13145345863171095798225 : Int) = (519192629551662506449 : Int) * 114653154615 * 114653154615 := rfl
  have hBridge37 : (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) = N3.frac (519192629551662506449) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G032082P08LogY ^ 2) = (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogY) := pow_two q11EdgeS000G032082P08LogY
  have hBridge39 : (q11EdgeS000G032082P08LogY ^ 2) = N3.frac (519192629551662506449) (13145345863171095798225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13145345863171095798225 - (519192629551662506449 : Int) * 1) * (13145345863171095798225 : Int) = (12626153233619433291776 : Int) * 1 * 13145345863171095798225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G032082P08LogY ^ 2)) = N3.frac (12626153233619433291776) (13145345863171095798225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (591586304992578999734565394257494537766377367036505841090000216743918045703188887636272479282417071463562633396283854444575805555509134521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13145345863171095798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (568220830056208269602917779243442819993890342153941764240820417867190508127959002449990851315282731346777510362684967538850038965862400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12626153233619433291776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (446308718676768129865370336645079262386181189236173106644650146769982016528947182549604021642910269087262735999684352394719737181420457 : Int) * 13145345863171095798225 * (568220830056208269602917779243442819993890342153941764240820417867190508127959002449990851315282731346777510362684967538850038965862400000000000 : Int) = (446308718676768129865370336645079262386181189236173106644650146769982016528947182549604021642910269087262735999684352394719737181420457 : Int) * 591586304992578999734565394257494537766377367036505841090000216743918045703188887636272479282417071463562633396283854444575805555509134521484375 * (12626153233619433291776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G032082P08LogY) * q11EdgeS000G032082P08LogP6) / ((1 : Rat) - (q11EdgeS000G032082P08LogY ^ 2))) = N3.frac (446308718676768129865370336645079262386181189236173106644650146769982016528947182549604021642910269087262735999684352394719737181420457) (568220830056208269602917779243442819993890342153941764240820417867190508127959002449990851315282731346777510362684967538850038965862400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (568220830056208269602917779243442819993890342153941764240820417867190508127959002449990851315282731346777510362684967538850038965862400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (284110415028104134801458889621721409996945171076970882120410208933595254063979501224995425657641365673388755181342483769425019482931200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (446308718676768129865370336645079262386181189236173106644650146769982016528947182549604021642910269087262735999684352394719737181420457 : Int) * (284110415028104134801458889621721409996945171076970882120410208933595254063979501224995425657641365673388755181342483769425019482931200000000000 : Int) = (446308718676768129865370336645079262386181189236173106644650146769982016528947182549604021642910269087262735999684352394719737181420457 : Int) * 1 * 568220830056208269602917779243442819993890342153941764240820417867190508127959002449990851315282731346777510362684967538850038965862400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G032082P08LogY) * q11EdgeS000G032082P08LogP6) / ((1 : Rat) - (q11EdgeS000G032082P08LogY ^ 2)))) = N3.frac (446308718676768129865370336645079262386181189236173106644650146769982016528947182549604021642910269087262735999684352394719737181420457) (284110415028104134801458889621721409996945171076970882120410208933595254063979501224995425657641365673388755181342483769425019482931200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G032082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G032082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G032082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G032082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734938846065 : Int) * 68719476736 - (45933677879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G032082P08LogUp - q11EdgeS000G032082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734938846064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (45933677879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (734938846064 : Int) = (1 : Int) * 1099511627776 * (45933677879 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G032082P08LogUp - q11EdgeS000G032082P08LogDown) / q11EdgeS000G032082P08LogDown) = N3.frac (1) (734938846064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (284110415028104134801458889621721409996945171076970882120410208933595254063979501224995425657641365673388755181342483769425019482931200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4375300391432803675942466900174509713952955634585351584654317217577366912585284318864929555127677031370186829792674250049145300037140480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-155103117995946037451208960584130611484655527139811823459842694847601600288399032358411860758286137352195885714587672646328 : Int) * 284110415028104134801458889621721409996945171076970882120410208933595254063979501224995425657641365673388755181342483769425019482931200000000000 - (446308718676768129865370336645079262386181189236173106644650146769982016528947182549604021642910269087262735999684352394719737181420457 : Int) * 385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875) * (4375300391432803675942466900174509713952955634585351584654317217577366912585284318864929555127677031370186829792674250049145300037140480000000000 : Int) = (-1762520168219227786564993366002303613257255837659240313567953650415183716892268792404120351879710023100237159177292716351116817860144652064973713 : Int) * 385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875 * 284110415028104134801458889621721409996945171076970882120410208933595254063979501224995425657641365673388755181342483769425019482931200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P08LogY) * q11EdgeS000G032082P08LogP6) / ((1 : Rat) - (q11EdgeS000G032082P08LogY ^ 2))))) = N3.frac (-1762520168219227786564993366002303613257255837659240313567953650415183716892268792404120351879710023100237159177292716351116817860144652064973713) (4375300391432803675942466900174509713952955634585351584654317217577366912585284318864929555127677031370186829792674250049145300037140480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G032082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4375300391432803675942466900174509713952955634585351584654317217577366912585284318864929555127677031370186829792674250049145300037140480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (213637714425429866989378266610083482126609161844987870344449082889519868778578335882076638433968605047372403798470422365680922853376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1762520168219227786564993366002303613257255837659240313567953650415183716892268792404120351879710023100237159177292716351116817860144652064973713 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4375300391432803675942466900174509713952955634585351584654317217577366912585284318864929555127677031370186829792674250049145300037140480000000000) * (213637714425429866989378266610083482126609161844987870344449082889519868778578335882076638433968605047372403798470422365680922853376000000000000000000000 : Int) = (62021824326427986932681829999336861834000913388396802325844037272412476258435389146437079564620845757844465441292124248360371346411633759597686262963667 : Int) * 4375300391432803675942466900174509713952955634585351584654317217577366912585284318864929555127677031370186829792674250049145300037140480000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P08LogY) * q11EdgeS000G032082P08LogP6) / ((1 : Rat) - (q11EdgeS000G032082P08LogY ^ 2))))) + ((q11EdgeS000G032082P08LogK : Rat) * L2.lo)) = N3.frac (62021824326427986932681829999336861834000913388396802325844037272412476258435389146437079564620845757844465441292124248360371346411633759597686262963667) (213637714425429866989378266610083482126609161844987870344449082889519868778578335882076638433968605047372403798470422365680922853376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (284110415028104134801458889621721409996945171076970882120410208933595254063979501224995425657641365673388755181342483769425019482931200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21876501957164018379712334500872548569764778172926757923271586087886834562926421594324647775638385156850934148963371250245726500185702400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-155103117995946037451208960584130611484655527139811823459842694847601600288399032358411860758286137352195885714587672646328 : Int) * 284110415028104134801458889621721409996945171076970882120410208933595254063979501224995425657641365673388755181342483769425019482931200000000000 + (446308718676768129865370336645079262386181189236173106644650146769982016528947182549604021642910269087262735999684352394719737181420457 : Int) * 385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875) * (21876501957164018379712334500872548569764778172926757923271586087886834562926421594324647775638385156850934148963371250245726500185702400000000000 : Int) = (-8812600772364596256602674830744486222944072780824298425469109828799795981884113416562735646759530782493004356448002237804193820513883734386118187 : Int) * 385029770304489825456787979513859696615605623116135151054939266803807500693451587807538657977629152721325762662462451171875 * 284110415028104134801458889621721409996945171076970882120410208933595254063979501224995425657641365673388755181342483769425019482931200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P08LogY) * q11EdgeS000G032082P08LogP6) / ((1 : Rat) - (q11EdgeS000G032082P08LogY ^ 2))))) = N3.frac (-8812600772364596256602674830744486222944072780824298425469109828799795981884113416562735646759530782493004356448002237804193820513883734386118187) (21876501957164018379712334500872548569764778172926757923271586087886834562926421594324647775638385156850934148963371250245726500185702400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21876501957164018379712334500872548569764778172926757923271586087886834562926421594324647775638385156850934148963371250245726500185702400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734938846064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21876501957164018379712334500872548569764778172926757923271586087886834562926421594324647775638385156850934148963371250245726500185702400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8812600772364596256602674830744486222944072780824298425469109828799795981884113416562735646759530782493004356448002237804193820513883734386118187 : Int) * 734938846064 + (1 : Int) * 21876501957164018379712334500872548569764778172926757923271586087886834562926421594324647775638385156850934148963371250245726500185702400000000000) * (21876501957164018379712334500872548569764778172926757923271586087886834562926421594324647775638385156850934148963371250245726500185702400000000000 : Int) = (-8812600772334829831716679667023056475546149764061761280847794791293250268980719126615093952721663066684150715658025133861038206450882134386118187 : Int) * 21876501957164018379712334500872548569764778172926757923271586087886834562926421594324647775638385156850934148963371250245726500185702400000000000 * 734938846064 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P08LogY) * q11EdgeS000G032082P08LogP6) / ((1 : Rat) - (q11EdgeS000G032082P08LogY ^ 2))))) + ((q11EdgeS000G032082P08LogUp - q11EdgeS000G032082P08LogDown) / q11EdgeS000G032082P08LogDown)) = N3.frac (-8812600772334829831716679667023056475546149764061761280847794791293250268980719126615093952721663066684150715658025133861038206450882134386118187) (21876501957164018379712334500872548569764778172926757923271586087886834562926421594324647775638385156850934148963371250245726500185702400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G032082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21876501957164018379712334500872548569764778172926757923271586087886834562926421594324647775638385156850934148963371250245726500185702400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (213637714425429866989378266610083482126609161844987870344449082889519868778578335882076638433968605047372403798470422365680922853376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8812600772334829831716679667023056475546149764061761280847794791293250268980719126615093952721663066684150715658025133861038206450882134386118187 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 21876501957164018379712334500872548569764778172926757923271586087886834562926421594324647775638385156850934148963371250245726500185702400000000000) * (213637714425429866989378266610083482126609161844987870344449082889519868778578335882076638433968605047372403798470422365680922853376000000000000000000000 : Int) = (62021824997925146123406084539821486923061868063546341735626637262213209397145315137583511607978399179830400285081937071127918387415583927458976345973293 : Int) * 21876501957164018379712334500872548569764778172926757923271586087886834562926421594324647775638385156850934148963371250245726500185702400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P08LogY) * q11EdgeS000G032082P08LogP6) / ((1 : Rat) - (q11EdgeS000G032082P08LogY ^ 2))))) + ((q11EdgeS000G032082P08LogUp - q11EdgeS000G032082P08LogDown) / q11EdgeS000G032082P08LogDown)) + ((q11EdgeS000G032082P08LogK : Rat) * L2.hi)) = N3.frac (62021824997925146123406084539821486923061868063546341735626637262213209397145315137583511607978399179830400285081937071127918387415583927458976345973293) (213637714425429866989378266610083482126609161844987870344449082889519868778578335882076638433968605047372403798470422365680922853376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (213637714425429866989378266610083482126609161844987870344449082889519868778578335882076638433968605047372403798470422365680922853376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319202614604 : Int) * 213637714425429866989378266610083482126609161844987870344449082889519868778578335882076638433968605047372403798470422365680922853376000000000000000000000 ≤ (62021824326427986932681829999336861834000913388396802325844037272412476258435389146437079564620845757844465441292124248360371346411633759597686262963667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168049558354363637357342670135606360605835069668178838209195525074056011732862973629956760297489945839461781958002824543648883255702685874535885116014592 rfl
  have hInt115 : (62021824326427986932681829999336861834000913388396802325844037272412476258435389146437079564620845757844465441292124248360371346411633759597686262963667 : Int) * 1099511627776 < ((319202614604 : Int)+1) * 213637714425429866989378266610083482126609161844987870344449082889519868778578335882076638433968605047372403798470422365680922853376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45588156071066229632035596474477121520774092176809032135253557815463857045715362252119878136478659207910621840467597822032039597673314125464114883985407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P08LogY) * q11EdgeS000G032082P08LogP6) / ((1 : Rat) - (q11EdgeS000G032082P08LogY ^ 2))))) + ((q11EdgeS000G032082P08LogK : Rat) * L2.lo))) = N3.frac (319202614604) 1099511627776 := root129_rdn_cert (319202614604 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (213637714425429866989378266610083482126609161844987870344449082889519868778578335882076638433968605047372403798470422365680922853376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319202618061 : Int)-1) * 213637714425429866989378266610083482126609161844987870344449082889519868778578335882076638433968605047372403798470422365680922853376000000000000000000000 < (62021824997925146123406084539821486923061868063546341735626637262213209397145315137583511607978399179830400285081937071127918387415583927458976345973293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155043052821767272238462289261591377202799106056827740860450150114525836180037825539723703894625148792847636011726169071284968299402185623775929452986367 rfl
  have hInt119 : (62021824997925146123406084539821486923061868063546341735626637262213209397145315137583511607978399179830400285081937071127918387415583927458976345973293 : Int) * 1099511627776 ≤ (319202618061 : Int) * 213637714425429866989378266610083482126609161844987870344449082889519868778578335882076638433968605047372403798470422365680922853376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58594661603662594750915977348492104923810055788160129483998932774994032598540510342352934539343456254524767786744253294395954553973814376224070547013632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P08LogY) * q11EdgeS000G032082P08LogP6) / ((1 : Rat) - (q11EdgeS000G032082P08LogY ^ 2))))) + ((q11EdgeS000G032082P08LogUp - q11EdgeS000G032082P08LogDown) / q11EdgeS000G032082P08LogDown)) + ((q11EdgeS000G032082P08LogK : Rat) * L2.hi))) = N3.frac (319202618061) 1099511627776 := root129_rup_cert (319202618061 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G032082P08LogPositive.lo = N3.frac (79800653651) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G032082P08LogPositive.hi = N3.frac (319202618061) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319202614604 : Int) * 274877906944 = (79800653651 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P08LogY) * q11EdgeS000G032082P08LogP6) / ((1 : Rat) - (q11EdgeS000G032082P08LogY ^ 2))))) + ((q11EdgeS000G032082P08LogK : Rat) * L2.lo))) = q11EdgeS000G032082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319202618061 : Int) * 1099511627776 = (319202618061 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G032082P08LogY * q11EdgeS000G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P08LogY) * q11EdgeS000G032082P08LogP6) / ((1 : Rat) - (q11EdgeS000G032082P08LogY ^ 2))))) + ((q11EdgeS000G032082P08LogUp - q11EdgeS000G032082P08LogDown) / q11EdgeS000G032082P08LogDown)) + ((q11EdgeS000G032082P08LogK : Rat) * L2.hi))) = q11EdgeS000G032082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G032082P08LogValue : QI := ⟨((79800653651 : Rat) / 274877906944), ((319202618061 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082P08LogValue_exact : logI q11EdgeS000G032082P08LogArgument = q11EdgeS000G032082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082P08LogArgument q11EdgeS000G032082P08LogK q11EdgeS000G032082P08LogPositive q11EdgeS000G032082P08LogValue q11EdgeS000G032082P08LogK_exact q11EdgeS000G032082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P08LogArgument = N3.frac (121736640360550280368992975654889) (91062577736614349865085506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91062577736614349865085506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91062577736614349865085506249999 rfl
  have hInt7 : (0 : Int) * 91062577736614349865085506250000 < (121736640360550280368992975654889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121736640360550280368992975654888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P08LogPositive.lo = N3.frac (79800653651) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G032082P08LogPositive.hi = N3.frac (319202618061) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G032082P08LogValue.lo = N3.frac (79800653651) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G032082P08LogValue.hi = N3.frac (319202618061) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79800653651 : Int) * 274877906944 = (79800653651 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G032082P08LogPositive.lo = q11EdgeS000G032082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319202618061 : Int) * 1099511627776 = (319202618061 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G032082P08LogPositive.hi = q11EdgeS000G032082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082P08AtanMagnitude : Rat := ((11019989057815667 : Rat) / 544501171875000)
def q11EdgeS000G032082P08AtanReduced : Rat := ((544501171875000 : Rat) / 11019989057815667)
def q11EdgeS000G032082P08AtanRatio : Rat := ((544501171875000 : Rat) / 11019989057815667)
def q11EdgeS000G032082P08AtanDown : Rat := ((13581804997 : Rat) / 274877906944)
def q11EdgeS000G032082P08AtanUp : Rat := ((54327219989 : Rat) / 1099511627776)
def q11EdgeS000G032082P08AtanIndex : Nat := 0
theorem q11EdgeS000G032082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082P08AtanArgument = q11EdgeS000G032082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082P08AtanArgument = N3.frac (11019989057815667) (544501171875000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (544501171875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544501171874999 rfl
  have hInt5 : (0 : Int) * 544501171875000 ≤ (11019989057815667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11019989057815667 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082P08AtanMagnitude = N3.frac (11019989057815667) (544501171875000) := rfl
  have hInt8 : (544501171875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (544501171875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11019989057815667 : Int) * 544501171875000 = (11019989057815667 : Int) * 544501171875000 := rfl
  have hBridge11 : q11EdgeS000G032082P08AtanArgument = q11EdgeS000G032082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082P08AtanMagnitude = q11EdgeS000G032082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G032082P08AtanMagnitude = N3.frac (11019989057815667) (544501171875000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (544501171875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544501171874999 rfl
  have hInt5 : (1 : Int) * 544501171875000 < (11019989057815667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10475487885940666 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (544501171875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11019989057815667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11019989057815667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 544501171875000 * (11019989057815667 : Int) = (544501171875000 : Int) * 1 * (11019989057815667 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082P08AtanMagnitude) = N3.frac (544501171875000) (11019989057815667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082P08AtanReduced = N3.frac (544501171875000) (11019989057815667) := rfl
  have hInt14 : (11019989057815667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11019989057815667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (544501171875000 : Int) * 11019989057815667 = (544501171875000 : Int) * 11019989057815667 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082P08AtanMagnitude) = q11EdgeS000G032082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082P08AtanIndex_exact : atIdx q11EdgeS000G032082P08AtanReduced = q11EdgeS000G032082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G032082P08AtanReduced = N3.frac (544501171875000) (11019989057815667) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11019989057815667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11019989057815666 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (544501171875000 : Int) * 8 < (1 : Int) * 11019989057815667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6663979682815666 rfl
  have hBridge13 : q11EdgeS000G032082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082P08AtanIndex]
theorem q11EdgeS000G032082P08AtanRatio_exact : (q11EdgeS000G032082P08AtanReduced - (q11EdgeS000G032082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082P08AtanReduced * ((q11EdgeS000G032082P08AtanIndex : Rat) / 4)) = q11EdgeS000G032082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G032082P08AtanReduced = N3.frac (544501171875000) (11019989057815667) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11019989057815667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11019989057815667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((544501171875000 : Int) * 1 - (0 : Int) * 11019989057815667) * (11019989057815667 : Int) = (544501171875000 : Int) * 11019989057815667 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082P08AtanReduced - ((q11EdgeS000G032082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (544501171875000) (11019989057815667) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11019989057815667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (544501171875000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11019989057815667 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082P08AtanReduced * ((q11EdgeS000G032082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082P08AtanReduced * ((q11EdgeS000G032082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11019989057815667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11019989057815667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (544501171875000 : Int) * 1 * (11019989057815667 : Int) = (544501171875000 : Int) * 11019989057815667 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P08AtanReduced - ((q11EdgeS000G032082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P08AtanReduced * ((q11EdgeS000G032082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (544501171875000) (11019989057815667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082P08AtanRatio = N3.frac (544501171875000) (11019989057815667) := rfl
  have hInt35 : (11019989057815667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11019989057815667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (544501171875000 : Int) * 11019989057815667 = (544501171875000 : Int) * 11019989057815667 := rfl
  have hBridge38 : ((q11EdgeS000G032082P08AtanReduced - ((q11EdgeS000G032082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P08AtanReduced * ((q11EdgeS000G032082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082P08AtanDown_exact : rdn q11EdgeS000G032082P08AtanRatio = q11EdgeS000G032082P08AtanDown := by
  have hBridge1 : q11EdgeS000G032082P08AtanRatio = N3.frac (544501171875000) (11019989057815667) := rfl
  have hInt2 : 0 < (11019989057815667 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54327219988 : Int) * 11019989057815667 ≤ (544501171875000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4916208138048004 rfl
  have hInt4 : (544501171875000 : Int) * 1099511627776 < ((54327219988 : Int)+1) * 11019989057815667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103780919767662 rfl
  have hBridge5 : (rdn q11EdgeS000G032082P08AtanRatio) = N3.frac (54327219988) 1099511627776 := root129_rdn_cert (54327219988 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54327219988 : Int) * 274877906944 = (13581804997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082P08AtanRatio) = q11EdgeS000G032082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082P08AtanUp_exact : rup q11EdgeS000G032082P08AtanRatio = q11EdgeS000G032082P08AtanUp := by
  have hBridge1 : q11EdgeS000G032082P08AtanRatio = N3.frac (544501171875000) (11019989057815667) := rfl
  have hInt2 : 0 < (11019989057815667 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54327219989 : Int)-1) * 11019989057815667 < (544501171875000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4916208138048003 rfl
  have hInt4 : (544501171875000 : Int) * 1099511627776 ≤ (54327219989 : Int) * 11019989057815667 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6103780919767663 rfl
  have hBridge5 : (rup q11EdgeS000G032082P08AtanRatio) = N3.frac (54327219989) 1099511627776 := root129_rup_cert (54327219989 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P08AtanUp = N3.frac (54327219989) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54327219989 : Int) * 1099511627776 = (54327219989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082P08AtanRatio) = q11EdgeS000G032082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082P08AtanH0 : Rat := ((8526063026203181772261671531170582727547938065762378364327949463690781544524570282473532799043354713317491320331875613 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G032082P08AtanH1 : Rat := ((37589378221967296377614288422337504712652639728555735542305648116848894086605377885482485603803 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G032082P08AtanH2 : Rat := ((298411586367395404558003236544897239880546847731897354007778674304543853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G032082P08AtanH3 : Rat := ((564119018396956401121810908533275572609348746959 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G032082P08AtanH4 : Rat := ((829476312142268750080415 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G032082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P08AtanP1 : Rat := ((184465426976534170009 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G032082P08AtanP2 : Rat := ((34027493749635060302152202863166515060081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G032082P08AtanP3 : Rat := ((6276896163467779109458503676801297088866563441263198103310729 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G032082P08AtanP4 : Rat := ((1157870330881453095924847569933326634302559923039579260915705617689039779039726561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G032082P08AtanP5 : Rat := ((213587044969508143384161871373650371138449637390967026255023236872490097054054160279124118284446909049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G032082P08AtanP6 : Rat := ((39399425446956524363802094768516698385084099233110986126721043247418821620143167594713544802922814870503343175790726511441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G032082P08AtanH6_exact : hsum (-q11EdgeS000G032082P08AtanDown ^ 2) 6 0 = q11EdgeS000G032082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13581804997 : Int) * (13581804997 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08AtanDown ^ 2) = (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) := pow_two q11EdgeS000G032082P08AtanDown
  have hBridge8 : (q11EdgeS000G032082P08AtanDown ^ 2) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P08AtanDown ^ 2)) = N3.frac (-184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082P08AtanH5_exact : hsum (-q11EdgeS000G032082P08AtanDown ^ 2) 5 1 = q11EdgeS000G032082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13581804997 : Int) * (13581804997 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08AtanDown ^ 2) = (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) := pow_two q11EdgeS000G032082P08AtanDown
  have hBridge8 : (q11EdgeS000G032082P08AtanDown ^ 2) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P08AtanDown ^ 2)) = N3.frac (-184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-184465426976534170009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH6)) = q11EdgeS000G032082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P08AtanDown ^ 2) 5 0 q11EdgeS000G032082P08AtanH6 q11EdgeS000G032082P08AtanH5 q11EdgeS000G032082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_87fa7ef4ee916ab6 : q11EdgeS000G032082P08AtanH4 = N3.frac (829476312142268750080415) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanH4_exact : hsum (-q11EdgeS000G032082P08AtanDown ^ 2) 4 2 = q11EdgeS000G032082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13581804997 : Int) * (13581804997 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08AtanDown ^ 2) = (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) := pow_two q11EdgeS000G032082P08AtanDown
  have hBridge8 : (q11EdgeS000G032082P08AtanDown ^ 2) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P08AtanDown ^ 2)) = N3.frac (-184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P08AtanH4 = N3.frac (829476312142268750080415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_87fa7ef4ee916ab6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-184465426976534170009 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-184465426976534170009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH5) = N3.frac (-184465426976534170009) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-184465426976534170009 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829476312142268750080415 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH5)) = N3.frac (829476312142268750080415) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829476312142268750080415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829476312142268750080415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH5)) = q11EdgeS000G032082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P08AtanDown ^ 2) 4 1 q11EdgeS000G032082P08AtanH5 q11EdgeS000G032082P08AtanH4 q11EdgeS000G032082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1f2ccd89694a09d1 : q11EdgeS000G032082P08AtanH3 = N3.frac (564119018396956401121810908533275572609348746959) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanH3_exact : hsum (-q11EdgeS000G032082P08AtanDown ^ 2) 3 3 = q11EdgeS000G032082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13581804997 : Int) * (13581804997 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08AtanDown ^ 2) = (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) := pow_two q11EdgeS000G032082P08AtanDown
  have hBridge8 : (q11EdgeS000G032082P08AtanDown ^ 2) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P08AtanDown ^ 2)) = N3.frac (-184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P08AtanH3 = N3.frac (564119018396956401121810908533275572609348746959) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1f2ccd89694a09d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P08AtanH4 = N3.frac (829476312142268750080415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_87fa7ef4ee916ab6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-184465426976534170009 : Int) * (829476312142268750080415 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-153009702086244539610047909817785914031273735 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH4) = N3.frac (-153009702086244539610047909817785914031273735) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-153009702086244539610047909817785914031273735 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564119018396956401121810908533275572609348746959 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH4)) = N3.frac (564119018396956401121810908533275572609348746959) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564119018396956401121810908533275572609348746959 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564119018396956401121810908533275572609348746959 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH4)) = q11EdgeS000G032082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P08AtanDown ^ 2) 3 2 q11EdgeS000G032082P08AtanH4 q11EdgeS000G032082P08AtanH3 q11EdgeS000G032082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fbb1f43d6f084ef2 : q11EdgeS000G032082P08AtanH2 = N3.frac (298411586367395404558003236544897239880546847731897354007778674304543853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanH2_exact : hsum (-q11EdgeS000G032082P08AtanDown ^ 2) 2 4 = q11EdgeS000G032082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13581804997 : Int) * (13581804997 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08AtanDown ^ 2) = (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) := pow_two q11EdgeS000G032082P08AtanDown
  have hBridge8 : (q11EdgeS000G032082P08AtanDown ^ 2) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P08AtanDown ^ 2)) = N3.frac (-184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P08AtanH2 = N3.frac (298411586367395404558003236544897239880546847731897354007778674304543853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fbb1f43d6f084ef2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P08AtanH3 = N3.frac (564119018396956401121810908533275572609348746959) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1f2ccd89694a09d1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-184465426976534170009 : Int) * (564119018396956401121810908533275572609348746959 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-104060455594177897052925347995285005748361925046502732539631227752631 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH3) = N3.frac (-104060455594177897052925347995285005748361925046502732539631227752631) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-104060455594177897052925347995285005748361925046502732539631227752631 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298411586367395404558003236544897239880546847731897354007778674304543853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH3)) = N3.frac (298411586367395404558003236544897239880546847731897354007778674304543853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298411586367395404558003236544897239880546847731897354007778674304543853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298411586367395404558003236544897239880546847731897354007778674304543853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH3)) = q11EdgeS000G032082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P08AtanDown ^ 2) 2 3 q11EdgeS000G032082P08AtanH3 q11EdgeS000G032082P08AtanH2 q11EdgeS000G032082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e901c1f88ba838dc : q11EdgeS000G032082P08AtanH1 = N3.frac (37589378221967296377614288422337504712652639728555735542305648116848894086605377885482485603803) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanH1_exact : hsum (-q11EdgeS000G032082P08AtanDown ^ 2) 1 5 = q11EdgeS000G032082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13581804997 : Int) * (13581804997 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08AtanDown ^ 2) = (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) := pow_two q11EdgeS000G032082P08AtanDown
  have hBridge8 : (q11EdgeS000G032082P08AtanDown ^ 2) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P08AtanDown ^ 2)) = N3.frac (-184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P08AtanH1 = N3.frac (37589378221967296377614288422337504712652639728555735542305648116848894086605377885482485603803) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e901c1f88ba838dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P08AtanH2 = N3.frac (298411586367395404558003236544897239880546847731897354007778674304543853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fbb1f43d6f084ef2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-184465426976534170009 : Int) * (298411586367395404558003236544897239880546847731897354007778674304543853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-55046620694006496626587899467803703578496186390766369450227387220072333021084444786697904677 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH2) = N3.frac (-55046620694006496626587899467803703578496186390766369450227387220072333021084444786697904677) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-55046620694006496626587899467803703578496186390766369450227387220072333021084444786697904677 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37589378221967296377614288422337504712652639728555735542305648116848894086605377885482485603803 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH2)) = N3.frac (37589378221967296377614288422337504712652639728555735542305648116848894086605377885482485603803) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37589378221967296377614288422337504712652639728555735542305648116848894086605377885482485603803 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37589378221967296377614288422337504712652639728555735542305648116848894086605377885482485603803 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH2)) = q11EdgeS000G032082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P08AtanDown ^ 2) 1 4 q11EdgeS000G032082P08AtanH2 q11EdgeS000G032082P08AtanH1 q11EdgeS000G032082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_306bdf8666c07bb7 : q11EdgeS000G032082P08AtanH0 = N3.frac (8526063026203181772261671531170582727547938065762378364327949463690781544524570282473532799043354713317491320331875613) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanH0_exact : hsum (-q11EdgeS000G032082P08AtanDown ^ 2) 0 6 = q11EdgeS000G032082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13581804997 : Int) * (13581804997 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P08AtanDown ^ 2) = (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) := pow_two q11EdgeS000G032082P08AtanDown
  have hBridge8 : (q11EdgeS000G032082P08AtanDown ^ 2) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P08AtanDown ^ 2)) = N3.frac (-184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P08AtanH0 = N3.frac (8526063026203181772261671531170582727547938065762378364327949463690781544524570282473532799043354713317491320331875613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_306bdf8666c07bb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P08AtanH1 = N3.frac (37589378221967296377614288422337504712652639728555735542305648116848894086605377885482485603803) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e901c1f88ba838dc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-184465426976534170009 : Int) * (37589378221967296377614288422337504712652639728555735542305648116848894086605377885482485603803 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-6933940703497632147508090516768637114642969997794929699602826666182576615294390560869236780159830144694053818944227 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH1) = N3.frac (-6933940703497632147508090516768637114642969997794929699602826666182576615294390560869236780159830144694053818944227) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-6933940703497632147508090516768637114642969997794929699602826666182576615294390560869236780159830144694053818944227 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8526063026203181772261671531170582727547938065762378364327949463690781544524570282473532799043354713317491320331875613 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH1)) = N3.frac (8526063026203181772261671531170582727547938065762378364327949463690781544524570282473532799043354713317491320331875613) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8526063026203181772261671531170582727547938065762378364327949463690781544524570282473532799043354713317491320331875613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8526063026203181772261671531170582727547938065762378364327949463690781544524570282473532799043354713317491320331875613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P08AtanDown ^ 2)) * q11EdgeS000G032082P08AtanH1)) = q11EdgeS000G032082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P08AtanDown ^ 2) 0 5 q11EdgeS000G032082P08AtanH1 q11EdgeS000G032082P08AtanH0 q11EdgeS000G032082P08AtanH1_exact hBridge33
theorem q11EdgeS000G032082P08AtanP0_exact : (q11EdgeS000G032082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G032082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_83e541dba85d1613 : q11EdgeS000G032082P08AtanP1 = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanP1_exact : (q11EdgeS000G032082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G032082P08AtanP1 = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_83e541dba85d1613
  have hBridge2 : q11EdgeS000G032082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13581804997 : Int) * (13581804997 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P08AtanDown ^ 2) = (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) := pow_two q11EdgeS000G032082P08AtanDown
  have hBridge10 : (q11EdgeS000G032082P08AtanDown ^ 2) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (184465426976534170009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P08AtanP0 * (q11EdgeS000G032082P08AtanDown ^ 2)) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184465426976534170009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (184465426976534170009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P08AtanP0 * (q11EdgeS000G032082P08AtanDown ^ 2)) = q11EdgeS000G032082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P08AtanDown ^ 2) 0 q11EdgeS000G032082P08AtanP0 q11EdgeS000G032082P08AtanP1 q11EdgeS000G032082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b8dd6ad1fe6e38ae : q11EdgeS000G032082P08AtanP2 = N3.frac (34027493749635060302152202863166515060081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanP2_exact : (q11EdgeS000G032082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G032082P08AtanP2 = N3.frac (34027493749635060302152202863166515060081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b8dd6ad1fe6e38ae
  have hBridge2 : q11EdgeS000G032082P08AtanP1 = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_83e541dba85d1613
  have hBridge3 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13581804997 : Int) * (13581804997 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P08AtanDown ^ 2) = (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) := pow_two q11EdgeS000G032082P08AtanDown
  have hBridge10 : (q11EdgeS000G032082P08AtanDown ^ 2) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184465426976534170009 : Int) * (184465426976534170009 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (34027493749635060302152202863166515060081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P08AtanP1 * (q11EdgeS000G032082P08AtanDown ^ 2)) = N3.frac (34027493749635060302152202863166515060081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34027493749635060302152202863166515060081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (34027493749635060302152202863166515060081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P08AtanP1 * (q11EdgeS000G032082P08AtanDown ^ 2)) = q11EdgeS000G032082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P08AtanDown ^ 2) 1 q11EdgeS000G032082P08AtanP1 q11EdgeS000G032082P08AtanP2 q11EdgeS000G032082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d6a8203bbba1078b : q11EdgeS000G032082P08AtanP3 = N3.frac (6276896163467779109458503676801297088866563441263198103310729) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanP3_exact : (q11EdgeS000G032082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G032082P08AtanP3 = N3.frac (6276896163467779109458503676801297088866563441263198103310729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d6a8203bbba1078b
  have hBridge2 : q11EdgeS000G032082P08AtanP2 = N3.frac (34027493749635060302152202863166515060081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b8dd6ad1fe6e38ae
  have hBridge3 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13581804997 : Int) * (13581804997 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P08AtanDown ^ 2) = (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) := pow_two q11EdgeS000G032082P08AtanDown
  have hBridge10 : (q11EdgeS000G032082P08AtanDown ^ 2) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34027493749635060302152202863166515060081 : Int) * (184465426976534170009 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (6276896163467779109458503676801297088866563441263198103310729 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P08AtanP2 * (q11EdgeS000G032082P08AtanDown ^ 2)) = N3.frac (6276896163467779109458503676801297088866563441263198103310729) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6276896163467779109458503676801297088866563441263198103310729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (6276896163467779109458503676801297088866563441263198103310729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P08AtanP2 * (q11EdgeS000G032082P08AtanDown ^ 2)) = q11EdgeS000G032082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P08AtanDown ^ 2) 2 q11EdgeS000G032082P08AtanP2 q11EdgeS000G032082P08AtanP3 q11EdgeS000G032082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5294c1cfd3352859 : q11EdgeS000G032082P08AtanP4 = N3.frac (1157870330881453095924847569933326634302559923039579260915705617689039779039726561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanP4_exact : (q11EdgeS000G032082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G032082P08AtanP4 = N3.frac (1157870330881453095924847569933326634302559923039579260915705617689039779039726561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5294c1cfd3352859
  have hBridge2 : q11EdgeS000G032082P08AtanP3 = N3.frac (6276896163467779109458503676801297088866563441263198103310729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d6a8203bbba1078b
  have hBridge3 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13581804997 : Int) * (13581804997 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P08AtanDown ^ 2) = (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) := pow_two q11EdgeS000G032082P08AtanDown
  have hBridge10 : (q11EdgeS000G032082P08AtanDown ^ 2) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6276896163467779109458503676801297088866563441263198103310729 : Int) * (184465426976534170009 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1157870330881453095924847569933326634302559923039579260915705617689039779039726561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P08AtanP3 * (q11EdgeS000G032082P08AtanDown ^ 2)) = N3.frac (1157870330881453095924847569933326634302559923039579260915705617689039779039726561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1157870330881453095924847569933326634302559923039579260915705617689039779039726561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1157870330881453095924847569933326634302559923039579260915705617689039779039726561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P08AtanP3 * (q11EdgeS000G032082P08AtanDown ^ 2)) = q11EdgeS000G032082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P08AtanDown ^ 2) 3 q11EdgeS000G032082P08AtanP3 q11EdgeS000G032082P08AtanP4 q11EdgeS000G032082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_40f56aaed293e29f : q11EdgeS000G032082P08AtanP5 = N3.frac (213587044969508143384161871373650371138449637390967026255023236872490097054054160279124118284446909049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanP5_exact : (q11EdgeS000G032082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G032082P08AtanP5 = N3.frac (213587044969508143384161871373650371138449637390967026255023236872490097054054160279124118284446909049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_40f56aaed293e29f
  have hBridge2 : q11EdgeS000G032082P08AtanP4 = N3.frac (1157870330881453095924847569933326634302559923039579260915705617689039779039726561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5294c1cfd3352859
  have hBridge3 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13581804997 : Int) * (13581804997 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P08AtanDown ^ 2) = (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) := pow_two q11EdgeS000G032082P08AtanDown
  have hBridge10 : (q11EdgeS000G032082P08AtanDown ^ 2) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1157870330881453095924847569933326634302559923039579260915705617689039779039726561 : Int) * (184465426976534170009 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (213587044969508143384161871373650371138449637390967026255023236872490097054054160279124118284446909049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P08AtanP4 * (q11EdgeS000G032082P08AtanDown ^ 2)) = N3.frac (213587044969508143384161871373650371138449637390967026255023236872490097054054160279124118284446909049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213587044969508143384161871373650371138449637390967026255023236872490097054054160279124118284446909049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (213587044969508143384161871373650371138449637390967026255023236872490097054054160279124118284446909049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P08AtanP4 * (q11EdgeS000G032082P08AtanDown ^ 2)) = q11EdgeS000G032082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P08AtanDown ^ 2) 4 q11EdgeS000G032082P08AtanP4 q11EdgeS000G032082P08AtanP5 q11EdgeS000G032082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_46998ddb583f6254 : q11EdgeS000G032082P08AtanP6 = N3.frac (39399425446956524363802094768516698385084099233110986126721043247418821620143167594713544802922814870503343175790726511441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanP6_exact : (q11EdgeS000G032082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G032082P08AtanP6 = N3.frac (39399425446956524363802094768516698385084099233110986126721043247418821620143167594713544802922814870503343175790726511441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_46998ddb583f6254
  have hBridge2 : q11EdgeS000G032082P08AtanP5 = N3.frac (213587044969508143384161871373650371138449637390967026255023236872490097054054160279124118284446909049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_40f56aaed293e29f
  have hBridge3 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13581804997 : Int) * (13581804997 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184465426976534170009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P08AtanDown ^ 2) = (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanDown) := pow_two q11EdgeS000G032082P08AtanDown
  have hBridge10 : (q11EdgeS000G032082P08AtanDown ^ 2) = N3.frac (184465426976534170009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213587044969508143384161871373650371138449637390967026255023236872490097054054160279124118284446909049 : Int) * (184465426976534170009 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (39399425446956524363802094768516698385084099233110986126721043247418821620143167594713544802922814870503343175790726511441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P08AtanP5 * (q11EdgeS000G032082P08AtanDown ^ 2)) = N3.frac (39399425446956524363802094768516698385084099233110986126721043247418821620143167594713544802922814870503343175790726511441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39399425446956524363802094768516698385084099233110986126721043247418821620143167594713544802922814870503343175790726511441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (39399425446956524363802094768516698385084099233110986126721043247418821620143167594713544802922814870503343175790726511441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P08AtanP5 * (q11EdgeS000G032082P08AtanDown ^ 2)) = q11EdgeS000G032082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P08AtanDown ^ 2) 5 q11EdgeS000G032082P08AtanP5 q11EdgeS000G032082P08AtanP6 q11EdgeS000G032082P08AtanP5_exact hBridge19
def q11EdgeS000G032082P08AtanSeries : QI := ⟨((113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843 : Rat) / (45045 * 2 ^ 494)), ((113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G032082P08AtanShifted : QI := ⟨((113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843 : Rat) / (45045 * 2 ^ 494)), ((113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G032082P08AtanPositive : QI := ⟨((66856773041590589564520498933672904164416509156168880658666413195546166155584264600661109118548202178235866148173658730373852525266446113536421141098744430969610571063 : Rat) / (859165191650390625 * 2 ^ 494)), ((66856773041630556005510297727926843695816522977150114151836299793664880311541859659003441456146710967503734861303164629940240979275254538727409672368629731859351728841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G032082P08AtanValue : QI := ⟨((1672825752663 : Rat) / 1099511627776), ((1672825752665 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d5f8a6ef78a1bf2b : q11EdgeS000G032082P08AtanSeries.lo = N3.frac (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef0db8dd6fc7cdc2 : q11EdgeS000G032082P08AtanSeries.hi = N3.frac (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanSeries_exact : atser q11EdgeS000G032082P08AtanRatio = q11EdgeS000G032082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082P08AtanRatio q11EdgeS000G032082P08AtanDown q11EdgeS000G032082P08AtanUp q11EdgeS000G032082P08AtanH0 q11EdgeS000G032082P08AtanP6 q11EdgeS000G032082P08AtanSeries
    q11EdgeS000G032082P08AtanDown_exact q11EdgeS000G032082P08AtanUp_exact q11EdgeS000G032082P08AtanH0_exact q11EdgeS000G032082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P08AtanDown = N3.frac (13581804997) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G032082P08AtanUp = N3.frac (54327219989) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082P08AtanH0 = N3.frac (8526063026203181772261671531170582727547938065762378364327949463690781544524570282473532799043354713317491320331875613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_306bdf8666c07bb7
  have hBridge7 : q11EdgeS000G032082P08AtanP6 = N3.frac (39399425446956524363802094768516698385084099233110986126721043247418821620143167594713544802922814870503343175790726511441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_46998ddb583f6254
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (13581804997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13581804997 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13581804997 : Int) * (8526063026203181772261671531170582727547938065762378364327949463690781544524570282473532799043354713317491320331875613 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (115799325414023316131802886393625261748412474778617985083234030572718926844259186651776729290290431864979006061987595899025838161 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanH0) = N3.frac (115799325414023316131802886393625261748412474778617985083234030572718926844259186651776729290290431864979006061987595899025838161) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13581804997 : Int) * (39399425446956524363802094768516698385084099233110986126721043247418821620143167594713544802922814870503343175790726511441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (535115313414403081046039536646107652404477049229510659231497540402846058832312109493288893587920467213508214250160338759349751470677 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanP6) = N3.frac (535115313414403081046039536646107652404477049229510659231497540402846058832312109493288893587920467213508214250160338759349751470677) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (535115313414403081046039536646107652404477049229510659231497540402846058832312109493288893587920467213508214250160338759349751470677 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (535115313414403081046039536646107652404477049229510659231497540402846058832312109493288893587920467213508214250160338759349751470677 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanP6) / (13 : Rat)) = N3.frac (535115313414403081046039536646107652404477049229510659231497540402846058832312109493288893587920467213508214250160338759349751470677) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((115799325414023316131802886393625261748412474778617985083234030572718926844259186651776729290290431864979006061987595899025838161 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (535115313414403081046039536646107652404477049229510659231497540402846058832312109493288893587920467213508214250160338759349751470677 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanH0) - ((q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanP6) / (13 : Rat))) = N3.frac (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((115799325414023316131802886393625261748412474778617985083234030572718926844259186651776729290290431864979006061987595899025838161 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (535115313414403081046039536646107652404477049229510659231497540402846058832312109493288893587920467213508214250160338759349751470677 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (113744145439412554326446694417591716420579431417919088786978088906321291738049459934037168968368806651218980244913616100285402999852661677638547029731453 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanH0) + ((q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanP6) / (13 : Rat))) = N3.frac (113744145439412554326446694417591716420579431417919088786978088906321291738049459934037168968368806651218980244913616100285402999852661677638547029731453) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54327219989 : Int) * 274877906944 - (13581804997 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G032082P08AtanUp - q11EdgeS000G032082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((113744145439412554326446694417591716420579431417919088786978088906321291738049459934037168968368806651218980244913616100285402999852661677638547029731453 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanH0) + ((q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P08AtanUp - q11EdgeS000G032082P08AtanDown)) = N3.frac (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082P08AtanSeries.lo = N3.frac (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5f8a6ef78a1bf2b
  have hBridge52 : q11EdgeS000G032082P08AtanSeries.hi = N3.frac (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef0db8dd6fc7cdc2
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanH0) - ((q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanP6) / (13 : Rat))) = q11EdgeS000G032082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanH0) + ((q11EdgeS000G032082P08AtanDown * q11EdgeS000G032082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P08AtanUp - q11EdgeS000G032082P08AtanDown)) = q11EdgeS000G032082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fb076634e362a973 : q11EdgeS000G032082P08AtanShifted.lo = N3.frac (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86b5259011e9c907 : q11EdgeS000G032082P08AtanShifted.hi = N3.frac (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanShifted_exact : atanS q11EdgeS000G032082P08AtanReduced = q11EdgeS000G032082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082P08AtanReduced q11EdgeS000G032082P08AtanRatio q11EdgeS000G032082P08AtanIndex q11EdgeS000G032082P08AtanSeries q11EdgeS000G032082P08AtanShifted
    q11EdgeS000G032082P08AtanIndex_exact q11EdgeS000G032082P08AtanRatio_exact q11EdgeS000G032082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P08AtanSeries.lo = N3.frac (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5f8a6ef78a1bf2b
  have hBridge5 : q11EdgeS000G032082P08AtanSeries.hi = N3.frac (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef0db8dd6fc7cdc2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082P08AtanSeries.lo) = N3.frac (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082P08AtanSeries.hi) = N3.frac (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082P08AtanShifted.lo = N3.frac (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fb076634e362a973
  have hBridge17 : q11EdgeS000G032082P08AtanShifted.hi = N3.frac (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86b5259011e9c907
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082P08AtanSeries.lo) = q11EdgeS000G032082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082P08AtanSeries.hi) = q11EdgeS000G032082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4951537ae3f27742 : q11EdgeS000G032082P08AtanPositive.lo = N3.frac (66856773041590589564520498933672904164416509156168880658666413195546166155584264600661109118548202178235866148173658730373852525266446113536421141098744430969610571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_485698fde49b4b3d : q11EdgeS000G032082P08AtanPositive.hi = N3.frac (66856773041630556005510297727926843695816522977150114151836299793664880311541859659003441456146710967503734861303164629940240979275254538727409672368629731859351728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G032082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P08AtanPositive_exact : atanP q11EdgeS000G032082P08AtanMagnitude = q11EdgeS000G032082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082P08AtanMagnitude q11EdgeS000G032082P08AtanReduced q11EdgeS000G032082P08AtanShifted q11EdgeS000G032082P08AtanPositive
    q11EdgeS000G032082P08AtanReduced_exact q11EdgeS000G032082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P08AtanMagnitude = N3.frac (11019989057815667) (544501171875000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (544501171875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544501171874999 rfl
  have hInt7 : (1 : Int) * 544501171875000 < (11019989057815667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10475487885940666 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082P08AtanShifted.lo = N3.frac (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fb076634e362a973
  have hBridge24 : q11EdgeS000G032082P08AtanShifted.hi = N3.frac (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86b5259011e9c907
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (113744145441507943147944013610218551039863601929916514392876344395945594203463341324953521573567416307500674952797427158573675638893689909981647649220733 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66856773041590589564520498933672904164416509156168880658666413195546166155584264600661109118548202178235866148173658730373852525266446113536421141098744430969610571063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P08AtanShifted.hi) = N3.frac (66856773041590589564520498933672904164416509156168880658666413195546166155584264600661109118548202178235866148173658730373852525266446113536421141098744430969610571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (113744145439412550618097572455778364771525442460393057623952137745812423263771504942313981260445887862726947680624778310673478246241514075344769337939843 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66856773041630556005510297727926843695816522977150114151836299793664880311541859659003441456146710967503734861303164629940240979275254538727409672368629731859351728841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P08AtanShifted.lo) = N3.frac (66856773041630556005510297727926843695816522977150114151836299793664880311541859659003441456146710967503734861303164629940240979275254538727409672368629731859351728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082P08AtanPositive.lo = N3.frac (66856773041590589564520498933672904164416509156168880658666413195546166155584264600661109118548202178235866148173658730373852525266446113536421141098744430969610571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4951537ae3f27742
  have hBridge46 : q11EdgeS000G032082P08AtanPositive.hi = N3.frac (66856773041630556005510297727926843695816522977150114151836299793664880311541859659003441456146710967503734861303164629940240979275254538727409672368629731859351728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_485698fde49b4b3d
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66856773041590589564520498933672904164416509156168880658666413195546166155584264600661109118548202178235866148173658730373852525266446113536421141098744430969610571063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66856773041590589564520498933672904164416509156168880658666413195546166155584264600661109118548202178235866148173658730373852525266446113536421141098744430969610571063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P08AtanShifted.hi) = q11EdgeS000G032082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66856773041630556005510297727926843695816522977150114151836299793664880311541859659003441456146710967503734861303164629940240979275254538727409672368629731859351728841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66856773041630556005510297727926843695816522977150114151836299793664880311541859659003441456146710967503734861303164629940240979275254538727409672368629731859351728841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P08AtanShifted.lo) = q11EdgeS000G032082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082P08AtanValue_exact : atanI q11EdgeS000G032082P08AtanArgument = q11EdgeS000G032082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082P08AtanArgument q11EdgeS000G032082P08AtanMagnitude q11EdgeS000G032082P08AtanPositive q11EdgeS000G032082P08AtanValue
    q11EdgeS000G032082P08AtanMagnitude_exact q11EdgeS000G032082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P08AtanArgument = N3.frac (11019989057815667) (544501171875000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (544501171875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544501171874999 rfl
  have hInt7 : (0 : Int) * 544501171875000 ≤ (11019989057815667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11019989057815667 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P08AtanPositive.lo = N3.frac (66856773041590589564520498933672904164416509156168880658666413195546166155584264600661109118548202178235866148173658730373852525266446113536421141098744430969610571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4951537ae3f27742
  have hBridge10 : q11EdgeS000G032082P08AtanPositive.hi = N3.frac (66856773041630556005510297727926843695816522977150114151836299793664880311541859659003441456146710967503734861303164629940240979275254538727409672368629731859351728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_485698fde49b4b3d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1672825752663 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66856773041590589564520498933672904164416509156168880658666413195546166155584264600661109118548202178235866148173658730373852525266446113536421141098744430969610571063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1156980252967853589420925866721191748676273258245082983865727216032967904745444007724852390079770403114886377080471576321010330908681830089873632411384978296052645888 rfl
  have hInt13 : (66856773041590589564520498933672904164416509156168880658666413195546166155584264600661109118548202178235866148173658730373852525266446113536421141098744430969610571063 : Int) * 1099511627776 < ((1672825752663 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42786508324839605805136588888289175827087977784362299981900124423443553962484662979249893988824915797164614908033203838780694064239299673541951673188615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G032082P08AtanPositive.lo) = N3.frac (1672825752663) 1099511627776 := root129_rdn_cert (1672825752663 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1672825752665 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66856773041630556005510297727926843695816522977150114151836299793664880311541859659003441456146710967503734861303164629940240979275254538727409672368629731859351728841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1157058264267515075734580782014684668885521839190291620934416481545716665746853782049671649332372270120799818801737805976370159647624029557111876906226466087675887615 rfl
  have hInt17 : (66856773041630556005510297727926843695816522977150114151836299793664880311541859659003441456146710967503734861303164629940240979275254538727409672368629731859351728841 : Int) * 1099511627776 ≤ (1672825752665 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42786430313539944318822933972995682906878729203417091344831435157930805201483253204925074729572313930158701466311937609125334235500357474074713428693773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G032082P08AtanPositive.hi) = N3.frac (1672825752665) 1099511627776 := root129_rup_cert (1672825752665 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082P08AtanValue.lo = N3.frac (1672825752663) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G032082P08AtanValue.hi = N3.frac (1672825752665) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672825752663 : Int) * 1099511627776 = (1672825752663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082P08AtanPositive.lo) = q11EdgeS000G032082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672825752665 : Int) * 1099511627776 = (1672825752665 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082P08AtanPositive.hi) = q11EdgeS000G032082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082P08 : EV := ⟨⟨((-989968684171 : Rat) / 1099511627776), ((-494984341087 : Rat) / 549755813888)⟩, ⟨((79800653651 : Rat) / 549755813888), ((319202618061 : Rat) / 2199023255552)⟩, ⟨((1672825752663 : Rat) / 1099511627776), ((1672825752665 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G032082P08AtU_exact : edge q11EdgeS000G032082P08U q11EdgeS000G032082Y = q11EdgeS000G032082P08 := by
  refine q11Edge082_exact q11EdgeS000G032082P08U q11EdgeS000G032082Y q11EdgeS000G032082P08LogArgument q11EdgeS000G032082P08AtanArgument q11EdgeS000G032082P08LogValue q11EdgeS000G032082P08AtanValue q11EdgeS000G032082P08
    q11EdgeS000G032082P08LogArgument_exact q11EdgeS000G032082P08AtanArgument_exact q11EdgeS000G032082P08LogValue_exact q11EdgeS000G032082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P08U = N3.frac (11019989057815667) (9542671415102500) := rfl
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
  have hInt18 : (0 : Int) * 9542671415102500 ≤ (11019989057815667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11019989057815667 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082P08LogValue.lo = N3.frac (79800653651) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G032082P08LogValue.hi = N3.frac (319202618061) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79800653651 : Int) * (549755813888 : Int) = (79800653651 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.lo) = N3.frac (79800653651) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319202618061 : Int) * (2199023255552 : Int) = (319202618061 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.hi) = N3.frac (319202618061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082P08AtanValue.lo = N3.frac (1672825752663) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G032082P08AtanValue.hi = N3.frac (1672825752665) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79800653651 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-469955160237 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.lo) - (1 : Rat)) = N3.frac (-469955160237) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11019989057815667 : Int) * (-469955160237 : Int) * (5246139090475427582443520000 : Int) = (-5178900723475748442194033079 : Int) * 9542671415102500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5178900723475748442194033079) (5246139090475427582443520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (1672825752663 : Int) * (2098455636190171032977408 : Int) = (182171116533536480390625 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082P08AtanValue.lo) = N3.frac (182171116533536480390625) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5178900723475748442194033079 : Int) * 2098455636190171032977408 + (182171116533536480390625 : Int) * 5246139090475427582443520000) * (5246139090475427582443520000 : Int) = (-4723472932141907241217470579 : Int) * 5246139090475427582443520000 * 2098455636190171032977408 := rfl
  have hBridge57 : ((q11EdgeS000G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P08AtanValue.lo)) = N3.frac (-4723472932141907241217470579) (5246139090475427582443520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319202618061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879820637491 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879820637491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9542671415102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (20984556361901710329774080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11019989057815667 : Int) * (-1879820637491 : Int) * (20984556361901710329774080000 : Int) = (-20715602855806891595907371497 : Int) * 9542671415102500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.hi) - (1 : Rat))) = N3.frac (-20715602855806891595907371497) (20984556361901710329774080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (1672825752665 : Int) * (2098455636190171032977408 : Int) = (182171116533754280859375 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082P08AtanValue.hi) = N3.frac (182171116533754280859375) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (20984556361901710329774080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (20984556361901710329774080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20715602855806891595907371497 : Int) * 2098455636190171032977408 + (182171116533754280859375 : Int) * 20984556361901710329774080000) * (20984556361901710329774080000 : Int) = (-18893891690469348787313621497 : Int) * 20984556361901710329774080000 * 2098455636190171032977408 := rfl
  have hBridge77 : ((q11EdgeS000G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P08AtanValue.hi)) = N3.frac (-18893891690469348787313621497) (20984556361901710329774080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5246139090475427582443520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-989968684171 : Int) * 5246139090475427582443520000 ≤ (-4723472932141907241217470579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781741583988558999842717696 rfl
  have hInt80 : (-4723472932141907241217470579 : Int) * 1099511627776 < ((-989968684171 : Int)+1) * 5246139090475427582443520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4464397506486868582600802303 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P08AtanValue.lo))) = N3.frac (-989968684171) 1099511627776 := root129_rdn_cert (-989968684171 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (20984556361901710329774080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-989968682174 : Int)-1) * 20984556361901710329774080000 < (-18893891690469348787313621497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7454521471139052689008099327 rfl
  have hInt84 : (-18893891690469348787313621497 : Int) * 1099511627776 ≤ (-989968682174 : Int) * 20984556361901710329774080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13530034890762657640765980672 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P08AtanValue.hi))) = N3.frac (-989968682174) 1099511627776 := root129_rup_cert (-989968682174 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082P08.g.lo = N3.frac (-989968684171) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-989968684171 : Int) * 1099511627776 = (-989968684171 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P08AtanValue.lo))) = q11EdgeS000G032082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082P08.g.hi = N3.frac (-494984341087) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-989968682174 : Int) * 549755813888 = (-494984341087 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P08AtanValue.hi))) = q11EdgeS000G032082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082P08.l.lo = N3.frac (79800653651) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79800653651 : Int) * 549755813888 = (79800653651 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.lo) = q11EdgeS000G032082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082P08.l.hi = N3.frac (319202618061) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319202618061 : Int) * 2199023255552 = (319202618061 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P08LogValue.hi) = q11EdgeS000G032082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082P08.a.lo = N3.frac (1672825752663) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1672825752663 : Int) * 1099511627776 = (1672825752663 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G032082P08AtanValue.lo = q11EdgeS000G032082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082P08.a.hi = N3.frac (1672825752665) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1672825752665 : Int) * 1099511627776 = (1672825752665 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G032082P08AtanValue.hi = q11EdgeS000G032082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082P08_exact : edge (q11EdgeS000G032082X - pinnedEdge 8) q11EdgeS000G032082Y = q11EdgeS000G032082P08 := by
  rw [q11EdgeS000G032082P08U_exact]
  exact q11EdgeS000G032082P08AtU_exact

end Li2Lean.P0.Q11Data
end
