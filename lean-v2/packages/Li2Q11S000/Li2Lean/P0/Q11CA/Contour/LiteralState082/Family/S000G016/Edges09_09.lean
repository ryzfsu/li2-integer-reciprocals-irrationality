/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G016.Coordinates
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
def q11EdgeS000G016082F00U : Rat := ((14532280145666266201461 : Rat) / 5000800873831521445000)
def q11EdgeS000G016082F00LogArgument : Rat := ((211208165544425363255618931234899269838534521 : Rat) / 25008009379714108465839870883494888025000000)
def q11EdgeS000G016082F00AtanArgument : Rat := ((14532280145666266201461 : Rat) / 144911394650000000000)
theorem q11EdgeS000G016082F00U_exact : q11EdgeS000G016082X + frequencyEdge 0 = q11EdgeS000G016082F00U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 2 + (1 : Int) * 5000800873831521445000) * (5000800873831521445000 : Int) = (14532280145666266201461 : Int) * 5000800873831521445000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G016082X + frequencyEdge 0) = N3.frac (14532280145666266201461) (5000800873831521445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082F00U = N3.frac (14532280145666266201461) (5000800873831521445000) := rfl
  have hInt9 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532280145666266201461 : Int) * 5000800873831521445000 = (14532280145666266201461 : Int) * 5000800873831521445000 := rfl
  have hBridge12 : (q11EdgeS000G016082X + frequencyEdge 0) = q11EdgeS000G016082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082F00LogArgument_exact : q11EdgeS000G016082F00U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082F00LogArgument := by
  have hBridge1 : q11EdgeS000G016082F00U = N3.frac (14532280145666266201461) (5000800873831521445000) := rfl
  have hInt2 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532280145666266201461 : Int) * (14532280145666266201461 : Int) * (25008009379714108465839870883494888025000000 : Int) = (211187166232125955206996431234899269838534521 : Int) * 5000800873831521445000 * 5000800873831521445000 := rfl
  have hBridge6 : (q11EdgeS000G016082F00U * q11EdgeS000G016082F00U) = N3.frac (211187166232125955206996431234899269838534521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00U ^ 2) = (q11EdgeS000G016082F00U * q11EdgeS000G016082F00U) := pow_two q11EdgeS000G016082F00U
  have hBridge8 : (q11EdgeS000G016082F00U ^ 2) = N3.frac (211187166232125955206996431234899269838534521) (25008009379714108465839870883494888025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt10 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28982278930000000 : Int) * (28982278930000000 : Int) * (1000320375188564338633594835339795521 : Int) = (839972491976321944900000000000000 : Int) * 1000160174766304289 * 1000160174766304289 := rfl
  have hBridge14 : (q11EdgeS000G016082Y * q11EdgeS000G016082Y) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G016082Y ^ 2) = (q11EdgeS000G016082Y * q11EdgeS000G016082Y) := pow_two q11EdgeS000G016082Y
  have hBridge16 : (q11EdgeS000G016082Y ^ 2) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := hBridge15.trans hBridge14
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211187166232125955206996431234899269838534521 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 25008009379714108465839870883494888025000000) * (25008009379714108465839870883494888025000000 : Int) = (211208165544425363255618931234899269838534521 : Int) * 25008009379714108465839870883494888025000000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082F00U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (211208165544425363255618931234899269838534521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082F00LogArgument = N3.frac (211208165544425363255618931234899269838534521) (25008009379714108465839870883494888025000000) := rfl
  have hInt23 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211208165544425363255618931234899269838534521 : Int) * 25008009379714108465839870883494888025000000 = (211208165544425363255618931234899269838534521 : Int) * 25008009379714108465839870883494888025000000 := rfl
  have hBridge26 : ((q11EdgeS000G016082F00U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082F00AtanArgument_exact : q11EdgeS000G016082F00U / q11EdgeS000G016082Y = q11EdgeS000G016082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G016082F00U = N3.frac (14532280145666266201461) (5000800873831521445000) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532280145666266201461 : Int) * 1000160174766304289 * (144911394650000000000 : Int) = (14532280145666266201461 : Int) * 5000800873831521445000 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082F00U / q11EdgeS000G016082Y) = N3.frac (14532280145666266201461) (144911394650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082F00AtanArgument = N3.frac (14532280145666266201461) (144911394650000000000) := rfl
  have hInt10 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14532280145666266201461 : Int) * 144911394650000000000 = (14532280145666266201461 : Int) * 144911394650000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082F00U / q11EdgeS000G016082Y) = q11EdgeS000G016082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082F00LogK : Int := 3
def q11EdgeS000G016082F00LogDown : Rat := ((580378645825 : Rat) / 549755813888)
def q11EdgeS000G016082F00LogUp : Rat := ((1160757291651 : Rat) / 1099511627776)
def q11EdgeS000G016082F00LogY : Rat := ((30622831937 : Rat) / 1130134459713)
theorem q11EdgeS000G016082F00LogK_exact : logRed q11EdgeS000G016082F00LogArgument = q11EdgeS000G016082F00LogK := by
  have hBridge1 : q11EdgeS000G016082F00LogArgument = N3.frac (211208165544425363255618931234899269838534521) (25008009379714108465839870883494888025000000) := rfl
  have hInt2 : (25008009379714108465839870883494888025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12422650402791591853910795998423290671647881 : Int) * 211208165544425363255618931234899269838534521 + (-104916995308777504616367750027633859147686287 : Int) * 25008009379714108465839870883494888025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082F00LogArgument.num = (211208165544425363255618931234899269838534521 : Int) ∧ q11EdgeS000G016082F00LogArgument.den = (25008009379714108465839870883494888025000000 : Nat) := N3.canonical hInt2 (12422650402791591853910795998423290671647881) (-104916995308777504616367750027633859147686287) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211208165544425363255618931234899269838534521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211208165544425363255618931234899269838534521 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211208165544425363255618931234899269838534521 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25008009379714108465839870883494888025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25008009379714108465839870883494888025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25008009379714108465839870883494888025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200064075037712867726718967067959104200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211208165544425363255618931234899269838534521 : Int) * 1 * (200064075037712867726718967067959104200000000 : Int) = (211208165544425363255618931234899269838534521 : Int) * 25008009379714108465839870883494888025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082F00LogArgument / pow2z (3 : Int)) = N3.frac (211208165544425363255618931234899269838534521) (200064075037712867726718967067959104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200064075037712867726718967067959104200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200064075037712867726718967067959104199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211208165544425363255618931234899269838534521 : Int) * 3 ≤ (4 : Int) * 200064075037712867726718967067959104200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166631803517575381140019074567138607284396437 rfl
  have hBridge42 : (q11EdgeS000G016082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200064075037712867726718967067959104200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200064075037712867726718967067959104199999999 rfl
  have hInt45 : (2 : Int) * 200064075037712867726718967067959104200000000 ≤ (211208165544425363255618931234899269838534521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233496346557850354313418859568779601115603563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G016082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G016082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211208165544425363255618931234899269838534521 : Int) - (Nat.log2 25008009379714108465839870883494888025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G016082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G016082F00LogDown_exact : rdn (q11EdgeS000G016082F00LogArgument / pow2z q11EdgeS000G016082F00LogK) = q11EdgeS000G016082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G016082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G016082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F00LogArgument = N3.frac (211208165544425363255618931234899269838534521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200064075037712867726718967067959104200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211208165544425363255618931234899269838534521 : Int) * 1 * (200064075037712867726718967067959104200000000 : Int) = (211208165544425363255618931234899269838534521 : Int) * 25008009379714108465839870883494888025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F00LogArgument / pow2z q11EdgeS000G016082F00LogK) = N3.frac (211208165544425363255618931234899269838534521) (200064075037712867726718967067959104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200064075037712867726718967067959104200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160757291650 : Int) * 200064075037712867726718967067959104200000000 ≤ (211208165544425363255618931234899269838534521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96048442904669305955754715408811945078455296 rfl
  have hInt18 : (211208165544425363255618931234899269838534521 : Int) * 1099511627776 < ((1160757291650 : Int)+1) * 200064075037712867726718967067959104200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104015632133043561770964251659147159121544703 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082F00LogArgument / pow2z q11EdgeS000G016082F00LogK)) = N3.frac (1160757291650) 1099511627776 := root129_rdn_cert (1160757291650 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082F00LogDown = N3.frac (580378645825) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160757291650 : Int) * 549755813888 = (580378645825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082F00LogArgument / pow2z q11EdgeS000G016082F00LogK)) = q11EdgeS000G016082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082F00LogUp_exact : rup (q11EdgeS000G016082F00LogArgument / pow2z q11EdgeS000G016082F00LogK) = q11EdgeS000G016082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G016082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G016082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F00LogArgument = N3.frac (211208165544425363255618931234899269838534521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200064075037712867726718967067959104200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211208165544425363255618931234899269838534521 : Int) * 1 * (200064075037712867726718967067959104200000000 : Int) = (211208165544425363255618931234899269838534521 : Int) * 25008009379714108465839870883494888025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F00LogArgument / pow2z q11EdgeS000G016082F00LogK) = N3.frac (211208165544425363255618931234899269838534521) (200064075037712867726718967067959104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200064075037712867726718967067959104200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160757291651 : Int)-1) * 200064075037712867726718967067959104200000000 < (211208165544425363255618931234899269838534521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96048442904669305955754715408811945078455295 rfl
  have hInt18 : (211208165544425363255618931234899269838534521 : Int) * 1099511627776 ≤ (1160757291651 : Int) * 200064075037712867726718967067959104200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104015632133043561770964251659147159121544704 rfl
  have hBridge19 : (rup (q11EdgeS000G016082F00LogArgument / pow2z q11EdgeS000G016082F00LogK)) = N3.frac (1160757291651) 1099511627776 := root129_rup_cert (1160757291651 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082F00LogUp = N3.frac (1160757291651) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160757291651 : Int) * 1099511627776 = (1160757291651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082F00LogArgument / pow2z q11EdgeS000G016082F00LogK)) = q11EdgeS000G016082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082F00LogY_exact : logCoordinate q11EdgeS000G016082F00LogDown = q11EdgeS000G016082F00LogY := by
  have hBridge1 : q11EdgeS000G016082F00LogDown = N3.frac (580378645825) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((580378645825 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (30622831937 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082F00LogDown - (1 : Rat)) = N3.frac (30622831937) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((580378645825 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1130134459713 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082F00LogDown + (1 : Rat)) = N3.frac (1130134459713) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30622831937 : Int) * 549755813888 * (1130134459713 : Int) = (30622831937 : Int) * 549755813888 * (1130134459713 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082F00LogDown - (1 : Rat)) / (q11EdgeS000G016082F00LogDown + (1 : Rat))) = N3.frac (30622831937) (1130134459713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082F00LogDown = ((q11EdgeS000G016082F00LogDown - (1 : Rat)) / (q11EdgeS000G016082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082F00LogDown = N3.frac (30622831937) (1130134459713) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt23 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30622831937 : Int) * 1130134459713 = (30622831937 : Int) * 1130134459713 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082F00LogDown = q11EdgeS000G016082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082F00LogH0 : Rat := ((2308262359811960053846807637876804992506737353701415154350328075469927472887342116070149844123196543081688771833384590164 : Rat) / 2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095)
def q11EdgeS000G016082F00LogH1 : Rat := ((602543958932645316232178141838763773750356872029716821391681102178946828875867073543950576493901 : Rat) / 1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255)
def q11EdgeS000G016082F00LogH2 : Rat := ((283084575513044374593721157964362765577847479217581739873167772192751264 : Rat) / 1414680527253113921457921866323644023893293134360033161782558080923445895)
def q11EdgeS000G016082F00LogH3 : Rat := ((31664904679430608503290479779324472029181089793 : Rat) / 221527749882680608287132596067000622632114894491)
def q11EdgeS000G016082F00LogH4 : Rat := ((173551638121744621543380 : Rat) / 1561026985259859846718451)
def q11EdgeS000G016082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082F00LogP1 : Rat := ((937757835841747171969 : Rat) / 1277203897030794420042369)
def q11EdgeS000G016082F00LogP2 : Rat := ((879389758682597236914582555747809259336961 : Rat) / 1631249794590648115568885480129731857563755132161)
def q11EdgeS000G016082F00LogP3 : Rat := ((824654636963588679495578604675535774545680812853554429784846209 : Rat) / 2083438594681858684328939475858457562461031706966594292807040082814529409)
def q11EdgeS000G016082F00LogP4 : Rat := ((773326347675836602429505828583597733327981026726304174152921482980804192557340715521 : Rat) / 2660975892352031670045330460967507870154848646161544512072668345820690294254873754991866576529921)
def q11EdgeS000G016082F00LogP5 : Rat := ((725192842195895080273300241983609652809000309472282787888462153581570010609892436142803922195980694430849 : Rat) / 3398608779617010554201020370084247997221920334330284957555096330313408606046315937873920191383545220369011924821816222849)
def q11EdgeS000G016082F00LogP6 : Rat := ((680055270265548240414797218948216611811416586827443867086388330117838691832233661490009839926500425849817373167602893781671681 : Rat) / 4340716377809918233634882255582075866242154625100892984286051381634558355898474191011034364775209542522751205615660046080349342725001234125889281)
theorem q11EdgeS000G016082F00LogH6_exact : hsum (q11EdgeS000G016082F00LogY ^ 2) 6 0 = q11EdgeS000G016082F00LogH6 := by
  have hBridge1 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt2 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge6 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge8 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082F00LogH5_exact : hsum (q11EdgeS000G016082F00LogY ^ 2) 5 1 = q11EdgeS000G016082F00LogH5 := by
  have hBridge1 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt2 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge6 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge8 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (937757835841747171969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1277203897030794420042369 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH6)) = q11EdgeS000G016082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F00LogY ^ 2) 5 0 q11EdgeS000G016082F00LogH6 q11EdgeS000G016082F00LogH5 q11EdgeS000G016082F00LogH6_exact hBridge32
theorem q11EdgeS000G016082F00LogH4_exact : hsum (q11EdgeS000G016082F00LogY ^ 2) 4 2 = q11EdgeS000G016082F00LogH4 := by
  have hBridge1 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt2 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge6 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge8 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F00LogH4 = N3.frac (173551638121744621543380) (1561026985259859846718451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14049242867338738620466059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (937757835841747171969 : Int) * (1 : Int) * (14049242867338738620466059 : Int) = (937757835841747171969 : Int) * 1277203897030794420042369 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH5) = N3.frac (937757835841747171969) (14049242867338738620466059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14049242867338738620466059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1561026985259859846718451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14049242867338738620466059 + (937757835841747171969 : Int) * 9) * (1561026985259859846718451 : Int) = (173551638121744621543380 : Int) * 9 * 14049242867338738620466059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH5)) = N3.frac (173551638121744621543380) (1561026985259859846718451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1561026985259859846718451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1561026985259859846718451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173551638121744621543380 : Int) * 1561026985259859846718451 = (173551638121744621543380 : Int) * 1561026985259859846718451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH5)) = q11EdgeS000G016082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F00LogY ^ 2) 4 1 q11EdgeS000G016082F00LogH5 q11EdgeS000G016082F00LogH4 q11EdgeS000G016082F00LogH5_exact hBridge32
theorem q11EdgeS000G016082F00LogH3_exact : hsum (q11EdgeS000G016082F00LogY ^ 2) 3 3 = q11EdgeS000G016082F00LogH3 := by
  have hBridge1 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt2 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge6 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge8 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F00LogH3 = N3.frac (31664904679430608503290479779324472029181089793) (221527749882680608287132596067000622632114894491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F00LogH4 = N3.frac (173551638121744621543380) (1561026985259859846718451) := rfl
  have hInt19 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1561026985259859846718451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221527749882680608287132596067000622632114894491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (937757835841747171969 : Int) * (173551638121744621543380 : Int) * (221527749882680608287132596067000622632114894491 : Int) = (18083267619093033700108912610097367450390580 : Int) * 1277203897030794420042369 * 1561026985259859846718451 := rfl
  have hBridge23 : ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH4) = N3.frac (18083267619093033700108912610097367450390580) (221527749882680608287132596067000622632114894491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221527749882680608287132596067000622632114894491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (221527749882680608287132596067000622632114894491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 221527749882680608287132596067000622632114894491 + (18083267619093033700108912610097367450390580 : Int) * 7) * (221527749882680608287132596067000622632114894491 : Int) = (31664904679430608503290479779324472029181089793 : Int) * 7 * 221527749882680608287132596067000622632114894491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH4)) = N3.frac (31664904679430608503290479779324472029181089793) (221527749882680608287132596067000622632114894491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221527749882680608287132596067000622632114894491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221527749882680608287132596067000622632114894491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31664904679430608503290479779324472029181089793 : Int) * 221527749882680608287132596067000622632114894491 = (31664904679430608503290479779324472029181089793 : Int) * 221527749882680608287132596067000622632114894491 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH4)) = q11EdgeS000G016082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F00LogY ^ 2) 3 2 q11EdgeS000G016082F00LogH4 q11EdgeS000G016082F00LogH3 q11EdgeS000G016082F00LogH4_exact hBridge32
theorem q11EdgeS000G016082F00LogH2_exact : hsum (q11EdgeS000G016082F00LogY ^ 2) 2 4 = q11EdgeS000G016082F00LogH2 := by
  have hBridge1 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt2 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge6 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge8 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F00LogH2 = N3.frac (283084575513044374593721157964362765577847479217581739873167772192751264) (1414680527253113921457921866323644023893293134360033161782558080923445895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F00LogH3 = N3.frac (31664904679430608503290479779324472029181089793) (221527749882680608287132596067000622632114894491) := rfl
  have hInt19 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (221527749882680608287132596067000622632114894491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282936105450622784291584373264728804778658626872006632356511616184689179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (937757835841747171969 : Int) * (31664904679430608503290479779324472029181089793 : Int) * (282936105450622784291584373264728804778658626872006632356511616184689179 : Int) = (29694012484318060427356939926792159837770469115021503331231201612417 : Int) * 1277203897030794420042369 * 221527749882680608287132596067000622632114894491 := rfl
  have hBridge23 : ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH3) = N3.frac (29694012484318060427356939926792159837770469115021503331231201612417) (282936105450622784291584373264728804778658626872006632356511616184689179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282936105450622784291584373264728804778658626872006632356511616184689179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1414680527253113921457921866323644023893293134360033161782558080923445895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282936105450622784291584373264728804778658626872006632356511616184689179 + (29694012484318060427356939926792159837770469115021503331231201612417 : Int) * 5) * (1414680527253113921457921866323644023893293134360033161782558080923445895 : Int) = (283084575513044374593721157964362765577847479217581739873167772192751264 : Int) * 5 * 282936105450622784291584373264728804778658626872006632356511616184689179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH3)) = N3.frac (283084575513044374593721157964362765577847479217581739873167772192751264) (1414680527253113921457921866323644023893293134360033161782558080923445895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1414680527253113921457921866323644023893293134360033161782558080923445895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1414680527253113921457921866323644023893293134360033161782558080923445895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283084575513044374593721157964362765577847479217581739873167772192751264 : Int) * 1414680527253113921457921866323644023893293134360033161782558080923445895 = (283084575513044374593721157964362765577847479217581739873167772192751264 : Int) * 1414680527253113921457921866323644023893293134360033161782558080923445895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH3)) = q11EdgeS000G016082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F00LogY ^ 2) 2 3 q11EdgeS000G016082F00LogH3 q11EdgeS000G016082F00LogH2 q11EdgeS000G016082F00LogH3_exact hBridge32
theorem q11EdgeS000G016082F00LogH1_exact : hsum (q11EdgeS000G016082F00LogY ^ 2) 1 5 = q11EdgeS000G016082F00LogH1 := by
  have hBridge1 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt2 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge6 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge8 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F00LogH1 = N3.frac (602543958932645316232178141838763773750356872029716821391681102178946828875867073543950576493901) (1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F00LogH2 = N3.frac (283084575513044374593721157964362765577847479217581739873167772192751264) (1414680527253113921457921866323644023893293134360033161782558080923445895) := rfl
  have hInt19 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1414680527253113921457921866323644023893293134360033161782558080923445895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (937757835841747171969 : Int) * (283084575513044374593721157964362765577847479217581739873167772192751264 : Int) * (1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255 : Int) = (265464778893292147844086887270222892263557054881643762064809915004581205010873854433450118816 : Int) * 1277203897030794420042369 * 1414680527253113921457921866323644023893293134360033161782558080923445895 := rfl
  have hBridge23 : ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH2) = N3.frac (265464778893292147844086887270222892263557054881643762064809915004581205010873854433450118816) (1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255 + (265464778893292147844086887270222892263557054881643762064809915004581205010873854433450118816 : Int) * 3) * (1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255 : Int) = (602543958932645316232178141838763773750356872029716821391681102178946828875867073543950576493901 : Int) * 3 * 1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH2)) = N3.frac (602543958932645316232178141838763773750356872029716821391681102178946828875867073543950576493901) (1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (602543958932645316232178141838763773750356872029716821391681102178946828875867073543950576493901 : Int) * 1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255 = (602543958932645316232178141838763773750356872029716821391681102178946828875867073543950576493901 : Int) * 1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH2)) = q11EdgeS000G016082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F00LogY ^ 2) 1 4 q11EdgeS000G016082F00LogH2 q11EdgeS000G016082F00LogH1 q11EdgeS000G016082F00LogH2_exact hBridge32
theorem q11EdgeS000G016082F00LogH0_exact : hsum (q11EdgeS000G016082F00LogY ^ 2) 0 6 = q11EdgeS000G016082F00LogH0 := by
  have hBridge1 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt2 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge6 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge8 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F00LogH0 = N3.frac (2308262359811960053846807637876804992506737353701415154350328075469927472887342116070149844123196543081688771833384590164) (2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F00LogH1 = N3.frac (602543958932645316232178141838763773750356872029716821391681102178946828875867073543950576493901) (1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255) := rfl
  have hInt19 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (937757835841747171969 : Int) * (602543958932645316232178141838763773750356872029716821391681102178946828875867073543950576493901 : Int) * (2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095 : Int) = (565040318928196055991337202315611677038361254925368356126863528724098411448578007611442566468307028655983374126661069 : Int) * 1277203897030794420042369 * 1806835482461256072253002164854480652574279944924505532888848876791826743012568599068551379125255 := rfl
  have hBridge23 : ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH1) = N3.frac (565040318928196055991337202315611677038361254925368356126863528724098411448578007611442566468307028655983374126661069) (2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095 + (565040318928196055991337202315611677038361254925368356126863528724098411448578007611442566468307028655983374126661069 : Int) * 1) * (2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095 : Int) = (2308262359811960053846807637876804992506737353701415154350328075469927472887342116070149844123196543081688771833384590164 : Int) * 1 * 2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH1)) = N3.frac (2308262359811960053846807637876804992506737353701415154350328075469927472887342116070149844123196543081688771833384590164) (2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2308262359811960053846807637876804992506737353701415154350328075469927472887342116070149844123196543081688771833384590164 : Int) * 2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095 = (2308262359811960053846807637876804992506737353701415154350328075469927472887342116070149844123196543081688771833384590164 : Int) * 2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082F00LogY ^ 2) * q11EdgeS000G016082F00LogH1)) = q11EdgeS000G016082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F00LogY ^ 2) 0 5 q11EdgeS000G016082F00LogH1 q11EdgeS000G016082F00LogH0 q11EdgeS000G016082F00LogH1_exact hBridge32
theorem q11EdgeS000G016082F00LogP0_exact : (q11EdgeS000G016082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082F00LogP0 := by
  have hBridge1 : q11EdgeS000G016082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082F00LogP1_exact : (q11EdgeS000G016082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082F00LogP1 := by
  have hBridge1 : q11EdgeS000G016082F00LogP1 = N3.frac (937757835841747171969) (1277203897030794420042369) := rfl
  have hBridge2 : q11EdgeS000G016082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt4 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge8 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge10 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (937757835841747171969 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1 * 1277203897030794420042369 := rfl
  have hBridge15 : (q11EdgeS000G016082F00LogP0 * (q11EdgeS000G016082F00LogY ^ 2)) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (937757835841747171969 : Int) * 1277203897030794420042369 = (937757835841747171969 : Int) * 1277203897030794420042369 := rfl
  have hBridge19 : (q11EdgeS000G016082F00LogP0 * (q11EdgeS000G016082F00LogY ^ 2)) = q11EdgeS000G016082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F00LogY ^ 2) 0 q11EdgeS000G016082F00LogP0 q11EdgeS000G016082F00LogP1 q11EdgeS000G016082F00LogP0_exact hBridge19
theorem q11EdgeS000G016082F00LogP2_exact : (q11EdgeS000G016082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082F00LogP2 := by
  have hBridge1 : q11EdgeS000G016082F00LogP2 = N3.frac (879389758682597236914582555747809259336961) (1631249794590648115568885480129731857563755132161) := rfl
  have hBridge2 : q11EdgeS000G016082F00LogP1 = N3.frac (937757835841747171969) (1277203897030794420042369) := rfl
  have hBridge3 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt4 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge8 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge10 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge9.trans hBridge8
  have hInt11 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1631249794590648115568885480129731857563755132161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (937757835841747171969 : Int) * (937757835841747171969 : Int) * (1631249794590648115568885480129731857563755132161 : Int) = (879389758682597236914582555747809259336961 : Int) * 1277203897030794420042369 * 1277203897030794420042369 := rfl
  have hBridge15 : (q11EdgeS000G016082F00LogP1 * (q11EdgeS000G016082F00LogY ^ 2)) = N3.frac (879389758682597236914582555747809259336961) (1631249794590648115568885480129731857563755132161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1631249794590648115568885480129731857563755132161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1631249794590648115568885480129731857563755132161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (879389758682597236914582555747809259336961 : Int) * 1631249794590648115568885480129731857563755132161 = (879389758682597236914582555747809259336961 : Int) * 1631249794590648115568885480129731857563755132161 := rfl
  have hBridge19 : (q11EdgeS000G016082F00LogP1 * (q11EdgeS000G016082F00LogY ^ 2)) = q11EdgeS000G016082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F00LogY ^ 2) 1 q11EdgeS000G016082F00LogP1 q11EdgeS000G016082F00LogP2 q11EdgeS000G016082F00LogP1_exact hBridge19
theorem q11EdgeS000G016082F00LogP3_exact : (q11EdgeS000G016082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082F00LogP3 := by
  have hBridge1 : q11EdgeS000G016082F00LogP3 = N3.frac (824654636963588679495578604675535774545680812853554429784846209) (2083438594681858684328939475858457562461031706966594292807040082814529409) := rfl
  have hBridge2 : q11EdgeS000G016082F00LogP2 = N3.frac (879389758682597236914582555747809259336961) (1631249794590648115568885480129731857563755132161) := rfl
  have hBridge3 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt4 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge8 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge10 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge9.trans hBridge8
  have hInt11 : (1631249794590648115568885480129731857563755132161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2083438594681858684328939475858457562461031706966594292807040082814529409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879389758682597236914582555747809259336961 : Int) * (937757835841747171969 : Int) * (2083438594681858684328939475858457562461031706966594292807040082814529409 : Int) = (824654636963588679495578604675535774545680812853554429784846209 : Int) * 1631249794590648115568885480129731857563755132161 * 1277203897030794420042369 := rfl
  have hBridge15 : (q11EdgeS000G016082F00LogP2 * (q11EdgeS000G016082F00LogY ^ 2)) = N3.frac (824654636963588679495578604675535774545680812853554429784846209) (2083438594681858684328939475858457562461031706966594292807040082814529409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2083438594681858684328939475858457562461031706966594292807040082814529409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2083438594681858684328939475858457562461031706966594292807040082814529409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (824654636963588679495578604675535774545680812853554429784846209 : Int) * 2083438594681858684328939475858457562461031706966594292807040082814529409 = (824654636963588679495578604675535774545680812853554429784846209 : Int) * 2083438594681858684328939475858457562461031706966594292807040082814529409 := rfl
  have hBridge19 : (q11EdgeS000G016082F00LogP2 * (q11EdgeS000G016082F00LogY ^ 2)) = q11EdgeS000G016082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F00LogY ^ 2) 2 q11EdgeS000G016082F00LogP2 q11EdgeS000G016082F00LogP3 q11EdgeS000G016082F00LogP2_exact hBridge19
theorem q11EdgeS000G016082F00LogP4_exact : (q11EdgeS000G016082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082F00LogP4 := by
  have hBridge1 : q11EdgeS000G016082F00LogP4 = N3.frac (773326347675836602429505828583597733327981026726304174152921482980804192557340715521) (2660975892352031670045330460967507870154848646161544512072668345820690294254873754991866576529921) := rfl
  have hBridge2 : q11EdgeS000G016082F00LogP3 = N3.frac (824654636963588679495578604675535774545680812853554429784846209) (2083438594681858684328939475858457562461031706966594292807040082814529409) := rfl
  have hBridge3 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt4 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge8 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge10 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge9.trans hBridge8
  have hInt11 : (2083438594681858684328939475858457562461031706966594292807040082814529409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2660975892352031670045330460967507870154848646161544512072668345820690294254873754991866576529921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (824654636963588679495578604675535774545680812853554429784846209 : Int) * (937757835841747171969 : Int) * (2660975892352031670045330460967507870154848646161544512072668345820690294254873754991866576529921 : Int) = (773326347675836602429505828583597733327981026726304174152921482980804192557340715521 : Int) * 2083438594681858684328939475858457562461031706966594292807040082814529409 * 1277203897030794420042369 := rfl
  have hBridge15 : (q11EdgeS000G016082F00LogP3 * (q11EdgeS000G016082F00LogY ^ 2)) = N3.frac (773326347675836602429505828583597733327981026726304174152921482980804192557340715521) (2660975892352031670045330460967507870154848646161544512072668345820690294254873754991866576529921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2660975892352031670045330460967507870154848646161544512072668345820690294254873754991866576529921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2660975892352031670045330460967507870154848646161544512072668345820690294254873754991866576529921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (773326347675836602429505828583597733327981026726304174152921482980804192557340715521 : Int) * 2660975892352031670045330460967507870154848646161544512072668345820690294254873754991866576529921 = (773326347675836602429505828583597733327981026726304174152921482980804192557340715521 : Int) * 2660975892352031670045330460967507870154848646161544512072668345820690294254873754991866576529921 := rfl
  have hBridge19 : (q11EdgeS000G016082F00LogP3 * (q11EdgeS000G016082F00LogY ^ 2)) = q11EdgeS000G016082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F00LogY ^ 2) 3 q11EdgeS000G016082F00LogP3 q11EdgeS000G016082F00LogP4 q11EdgeS000G016082F00LogP3_exact hBridge19
theorem q11EdgeS000G016082F00LogP5_exact : (q11EdgeS000G016082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082F00LogP5 := by
  have hBridge1 : q11EdgeS000G016082F00LogP5 = N3.frac (725192842195895080273300241983609652809000309472282787888462153581570010609892436142803922195980694430849) (3398608779617010554201020370084247997221920334330284957555096330313408606046315937873920191383545220369011924821816222849) := rfl
  have hBridge2 : q11EdgeS000G016082F00LogP4 = N3.frac (773326347675836602429505828583597733327981026726304174152921482980804192557340715521) (2660975892352031670045330460967507870154848646161544512072668345820690294254873754991866576529921) := rfl
  have hBridge3 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt4 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge8 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge10 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge9.trans hBridge8
  have hInt11 : (2660975892352031670045330460967507870154848646161544512072668345820690294254873754991866576529921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3398608779617010554201020370084247997221920334330284957555096330313408606046315937873920191383545220369011924821816222849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (773326347675836602429505828583597733327981026726304174152921482980804192557340715521 : Int) * (937757835841747171969 : Int) * (3398608779617010554201020370084247997221920334330284957555096330313408606046315937873920191383545220369011924821816222849 : Int) = (725192842195895080273300241983609652809000309472282787888462153581570010609892436142803922195980694430849 : Int) * 2660975892352031670045330460967507870154848646161544512072668345820690294254873754991866576529921 * 1277203897030794420042369 := rfl
  have hBridge15 : (q11EdgeS000G016082F00LogP4 * (q11EdgeS000G016082F00LogY ^ 2)) = N3.frac (725192842195895080273300241983609652809000309472282787888462153581570010609892436142803922195980694430849) (3398608779617010554201020370084247997221920334330284957555096330313408606046315937873920191383545220369011924821816222849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3398608779617010554201020370084247997221920334330284957555096330313408606046315937873920191383545220369011924821816222849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3398608779617010554201020370084247997221920334330284957555096330313408606046315937873920191383545220369011924821816222849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (725192842195895080273300241983609652809000309472282787888462153581570010609892436142803922195980694430849 : Int) * 3398608779617010554201020370084247997221920334330284957555096330313408606046315937873920191383545220369011924821816222849 = (725192842195895080273300241983609652809000309472282787888462153581570010609892436142803922195980694430849 : Int) * 3398608779617010554201020370084247997221920334330284957555096330313408606046315937873920191383545220369011924821816222849 := rfl
  have hBridge19 : (q11EdgeS000G016082F00LogP4 * (q11EdgeS000G016082F00LogY ^ 2)) = q11EdgeS000G016082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F00LogY ^ 2) 4 q11EdgeS000G016082F00LogP4 q11EdgeS000G016082F00LogP5 q11EdgeS000G016082F00LogP4_exact hBridge19
theorem q11EdgeS000G016082F00LogP6_exact : (q11EdgeS000G016082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082F00LogP6 := by
  have hBridge1 : q11EdgeS000G016082F00LogP6 = N3.frac (680055270265548240414797218948216611811416586827443867086388330117838691832233661490009839926500425849817373167602893781671681) (4340716377809918233634882255582075866242154625100892984286051381634558355898474191011034364775209542522751205615660046080349342725001234125889281) := rfl
  have hBridge2 : q11EdgeS000G016082F00LogP5 = N3.frac (725192842195895080273300241983609652809000309472282787888462153581570010609892436142803922195980694430849) (3398608779617010554201020370084247997221920334330284957555096330313408606046315937873920191383545220369011924821816222849) := rfl
  have hBridge3 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hInt4 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge8 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge10 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge9.trans hBridge8
  have hInt11 : (3398608779617010554201020370084247997221920334330284957555096330313408606046315937873920191383545220369011924821816222849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4340716377809918233634882255582075866242154625100892984286051381634558355898474191011034364775209542522751205615660046080349342725001234125889281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (725192842195895080273300241983609652809000309472282787888462153581570010609892436142803922195980694430849 : Int) * (937757835841747171969 : Int) * (4340716377809918233634882255582075866242154625100892984286051381634558355898474191011034364775209542522751205615660046080349342725001234125889281 : Int) = (680055270265548240414797218948216611811416586827443867086388330117838691832233661490009839926500425849817373167602893781671681 : Int) * 3398608779617010554201020370084247997221920334330284957555096330313408606046315937873920191383545220369011924821816222849 * 1277203897030794420042369 := rfl
  have hBridge15 : (q11EdgeS000G016082F00LogP5 * (q11EdgeS000G016082F00LogY ^ 2)) = N3.frac (680055270265548240414797218948216611811416586827443867086388330117838691832233661490009839926500425849817373167602893781671681) (4340716377809918233634882255582075866242154625100892984286051381634558355898474191011034364775209542522751205615660046080349342725001234125889281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4340716377809918233634882255582075866242154625100892984286051381634558355898474191011034364775209542522751205615660046080349342725001234125889281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4340716377809918233634882255582075866242154625100892984286051381634558355898474191011034364775209542522751205615660046080349342725001234125889281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (680055270265548240414797218948216611811416586827443867086388330117838691832233661490009839926500425849817373167602893781671681 : Int) * 4340716377809918233634882255582075866242154625100892984286051381634558355898474191011034364775209542522751205615660046080349342725001234125889281 = (680055270265548240414797218948216611811416586827443867086388330117838691832233661490009839926500425849817373167602893781671681 : Int) * 4340716377809918233634882255582075866242154625100892984286051381634558355898474191011034364775209542522751205615660046080349342725001234125889281 := rfl
  have hBridge19 : (q11EdgeS000G016082F00LogP5 * (q11EdgeS000G016082F00LogY ^ 2)) = q11EdgeS000G016082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F00LogY ^ 2) 5 q11EdgeS000G016082F00LogP5 q11EdgeS000G016082F00LogP6 q11EdgeS000G016082F00LogP5_exact hBridge19
def q11EdgeS000G016082F00LogPositive : QI := ⟨((586492714249 : Rat) / 274877906944), ((1172985428499 : Rat) / 549755813888)⟩
theorem q11EdgeS000G016082F00LogPositive_exact : logPos q11EdgeS000G016082F00LogArgument q11EdgeS000G016082F00LogK = q11EdgeS000G016082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082F00LogArgument q11EdgeS000G016082F00LogK q11EdgeS000G016082F00LogDown q11EdgeS000G016082F00LogUp q11EdgeS000G016082F00LogY q11EdgeS000G016082F00LogH0 q11EdgeS000G016082F00LogP6 q11EdgeS000G016082F00LogPositive
    q11EdgeS000G016082F00LogDown_exact q11EdgeS000G016082F00LogUp_exact q11EdgeS000G016082F00LogY_exact q11EdgeS000G016082F00LogH0_exact q11EdgeS000G016082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F00LogDown = N3.frac (580378645825) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G016082F00LogUp = N3.frac (1160757291651) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G016082F00LogY = N3.frac (30622831937) (1130134459713) := rfl
  have hBridge7 : q11EdgeS000G016082F00LogH0 = N3.frac (2308262359811960053846807637876804992506737353701415154350328075469927472887342116070149844123196543081688771833384590164) (2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095) := rfl
  have hBridge8 : q11EdgeS000G016082F00LogP6 = N3.frac (680055270265548240414797218948216611811416586827443867086388330117838691832233661490009839926500425849817373167602893781671681) (4340716377809918233634882255582075866242154625100892984286051381634558355898474191011034364775209542522751205615660046080349342725001234125889281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (580378645825 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580378645824 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1130134459713 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130134459712 rfl
  have hInt15 : (0 : Int) * 1130134459713 ≤ (30622831937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30622831937 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G016082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30622831937 : Int) * (2308262359811960053846807637876804992506737353701415154350328075469927472887342116070149844123196543081688771833384590164 : Int) * (2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735 : Int) = (70685530311024675651508260638669354796056362322598561150735011075928241299808201755038145578991394862009935321993675670477795267668 : Int) * 1130134459713 * 2307697319493031857790816300674489380829698992446489785994201211941203374475893538062538401556728236053032788459257929095 := rfl
  have hBridge21 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogH0) = N3.frac (70685530311024675651508260638669354796056362322598561150735011075928241299808201755038145578991394862009935321993675670477795267668) (2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (70685530311024675651508260638669354796056362322598561150735011075928241299808201755038145578991394862009935321993675670477795267668 : Int) * (2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735 : Int) = (141371060622049351303016521277338709592112724645197122301470022151856482599616403510076291157982789724019870643987351340955590535336 : Int) * 1 * 2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogH0)) = N3.frac (141371060622049351303016521277338709592112724645197122301470022151856482599616403510076291157982789724019870643987351340955590535336) (2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4340716377809918233634882255582075866242154625100892984286051381634558355898474191011034364775209542522751205615660046080349342725001234125889281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4905593158403582325181664962022620087422553872863401760909948877225728778352691696539330083056507595035311332768773337708896287826813936866120100408593036353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30622831937 : Int) * (680055270265548240414797218948216611811416586827443867086388330117838691832233661490009839926500425849817373167602893781671681 : Int) * (4905593158403582325181664962022620087422553872863401760909948877225728778352691696539330083056507595035311332768773337708896287826813936866120100408593036353 : Int) = (20825218249212997127388406403786229209372579276310981561087835693516649665654426015122720332545494973357887820654316749430994258175276097 : Int) * 1130134459713 * 4340716377809918233634882255582075866242154625100892984286051381634558355898474191011034364775209542522751205615660046080349342725001234125889281 := rfl
  have hBridge31 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogP6) = N3.frac (20825218249212997127388406403786229209372579276310981561087835693516649665654426015122720332545494973357887820654316749430994258175276097) (4905593158403582325181664962022620087422553872863401760909948877225728778352691696539330083056507595035311332768773337708896287826813936866120100408593036353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1130134459713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30622831937 : Int) * (30622831937 : Int) * (1277203897030794420042369 : Int) = (937757835841747171969 : Int) * 1130134459713 * 1130134459713 := rfl
  have hBridge36 : (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) = N3.frac (937757835841747171969) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G016082F00LogY ^ 2) = (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogY) := pow_two q11EdgeS000G016082F00LogY
  have hBridge38 : (q11EdgeS000G016082F00LogY ^ 2) = N3.frac (937757835841747171969) (1277203897030794420042369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1277203897030794420042369 - (937757835841747171969 : Int) * 1) * (1277203897030794420042369 : Int) = (1276266139194952672870400 : Int) * 1 * 1277203897030794420042369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G016082F00LogY ^ 2)) = N3.frac (1276266139194952672870400) (1277203897030794420042369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4905593158403582325181664962022620087422553872863401760909948877225728778352691696539330083056507595035311332768773337708896287826813936866120100408593036353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1277203897030794420042369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4901991338494921563688358112559720849858439965645453304578413005270890347921084596609156322504734186287073135605593257464365598318252967643727255269330124800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1276266139194952672870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20825218249212997127388406403786229209372579276310981561087835693516649665654426015122720332545494973357887820654316749430994258175276097 : Int) * 1277203897030794420042369 * (4901991338494921563688358112559720849858439965645453304578413005270890347921084596609156322504734186287073135605593257464365598318252967643727255269330124800 : Int) = (20825218249212997127388406403786229209372579276310981561087835693516649665654426015122720332545494973357887820654316749430994258175276097 : Int) * 4905593158403582325181664962022620087422553872863401760909948877225728778352691696539330083056507595035311332768773337708896287826813936866120100408593036353 * (1276266139194952672870400 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogP6) / ((1 : Rat) - (q11EdgeS000G016082F00LogY ^ 2))) = N3.frac (20825218249212997127388406403786229209372579276310981561087835693516649665654426015122720332545494973357887820654316749430994258175276097) (4901991338494921563688358112559720849858439965645453304578413005270890347921084596609156322504734186287073135605593257464365598318252967643727255269330124800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4901991338494921563688358112559720849858439965645453304578413005270890347921084596609156322504734186287073135605593257464365598318252967643727255269330124800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20825218249212997127388406403786229209372579276310981561087835693516649665654426015122720332545494973357887820654316749430994258175276097 : Int) * (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 : Int) = (20825218249212997127388406403786229209372579276310981561087835693516649665654426015122720332545494973357887820654316749430994258175276097 : Int) * 1 * 4901991338494921563688358112559720849858439965645453304578413005270890347921084596609156322504734186287073135605593257464365598318252967643727255269330124800 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogP6) / ((1 : Rat) - (q11EdgeS000G016082F00LogY ^ 2)))) = N3.frac (20825218249212997127388406403786229209372579276310981561087835693516649665654426015122720332545494973357887820654316749430994258175276097) (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G016082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G016082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G016082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G016082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160757291651 : Int) * 549755813888 - (580378645825 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G016082F00LogUp - q11EdgeS000G016082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160757291650 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (580378645825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1160757291650 : Int) = (1 : Int) * 1099511627776 * (580378645825 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G016082F00LogUp - q11EdgeS000G016082F00LogDown) / q11EdgeS000G016082F00LogDown) = N3.frac (1) (1160757291650) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((141371060622049351303016521277338709592112724645197122301470022151856482599616403510076291157982789724019870643987351340955590535336 : Int) * 2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 - (20825218249212997127388406403786229209372579276310981561087835693516649665654426015122720332545494973357887820654316749430994258175276097 : Int) * 2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735) * (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 : Int) = (132859953785944372062534222728192606567499980048031747868686576547425923134348841666176636685789214795361097238479946635500664957176571887377607370912222143 : Int) * 2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735 * 2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogP6) / ((1 : Rat) - (q11EdgeS000G016082F00LogY ^ 2))))) = N3.frac (132859953785944372062534222728192606567499980048031747868686576547425923134348841666176636685789214795361097238479946635500664957176571887377607370912222143) (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G016082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (46749032387685027729877072454068382738670730263189824147972230961522010306559415784923136925742475378866893154197628569263130171949891735493919899648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((132859953785944372062534222728192606567499980048031747868686576547425923134348841666176636685789214795361097238479946635500664957176571887377607370912222143 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400) * (46749032387685027729877072454068382738670730263189824147972230961522010306559415784923136925742475378866893154197628569263130171949891735493919899648000000000000000000000 : Int) = (99745982492379864626687759716958369678770143125064688787887420137267437242951681887481952344715114033459340198868200541479732260556048625251494104361433371365812236827523 : Int) * 2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogP6) / ((1 : Rat) - (q11EdgeS000G016082F00LogY ^ 2))))) + ((q11EdgeS000G016082F00LogK : Rat) * L2.lo)) = N3.frac (99745982492379864626687759716958369678770143125064688787887420137267437242951681887481952344715114033459340198868200541479732260556048625251494104361433371365812236827523) (46749032387685027729877072454068382738670730263189824147972230961522010306559415784923136925742475378866893154197628569263130171949891735493919899648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((141371060622049351303016521277338709592112724645197122301470022151856482599616403510076291157982789724019870643987351340955590535336 : Int) * 2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 + (20825218249212997127388406403786229209372579276310981561087835693516649665654426015122720332545494973357887820654316749430994258175276097 : Int) * 2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735) * (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 : Int) = (132859953785944372104184659226618600822276792855604206287431735100047886256524513053209936017098066825606537903570936582216440598485205386239595887262774337 : Int) * 2608008263346395901672720829735997413886127770492934202357929581208181679536366358181214837248627703171765738000477281410689088049735 * 2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogP6) / ((1 : Rat) - (q11EdgeS000G016082F00LogY ^ 2))))) = N3.frac (132859953785944372104184659226618600822276792855604206287431735100047886256524513053209936017098066825606537903570936582216440598485205386239595887262774337) (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160757291650 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((132859953785944372104184659226618600822276792855604206287431735100047886256524513053209936017098066825606537903570936582216440598485205386239595887262774337 : Int) * 1160757291650 + (1 : Int) * 2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400) * (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 : Int) = (132859953788055920906745619457692053460259935371346696116504976099739009327692209192799844315654804271238906327335157497505141579640211684113776020414870593 : Int) * 2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 * 1160757291650 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogP6) / ((1 : Rat) - (q11EdgeS000G016082F00LogY ^ 2))))) + ((q11EdgeS000G016082F00LogUp - q11EdgeS000G016082F00LogDown) / q11EdgeS000G016082F00LogDown)) = N3.frac (132859953788055920906745619457692053460259935371346696116504976099739009327692209192799844315654804271238906327335157497505141579640211684113776020414870593) (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G016082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (46749032387685027729877072454068382738670730263189824147972230961522010306559415784923136925742475378866893154197628569263130171949891735493919899648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((132859953788055920906745619457692053460259935371346696116504976099739009327692209192799844315654804271238906327335157497505141579640211684113776020414870593 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400) * (46749032387685027729877072454068382738670730263189824147972230961522010306559415784923136925742475378866893154197628569263130171949891735493919899648000000000000000000000 : Int) = (99745982492420139224839241035188842801143580863333627415561638496275868985623858001269213223311366787113658885784786695300439320909747921877255461611266056864347219182717 : Int) * 2450995669247460781844179056279860424929219982822726652289206502635445173960542298304578161252367093143536567802796628732182799159126483821863627634665062400 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogP6) / ((1 : Rat) - (q11EdgeS000G016082F00LogY ^ 2))))) + ((q11EdgeS000G016082F00LogUp - q11EdgeS000G016082F00LogDown) / q11EdgeS000G016082F00LogDown)) + ((q11EdgeS000G016082F00LogK : Rat) * L2.hi)) = N3.frac (99745982492420139224839241035188842801143580863333627415561638496275868985623858001269213223311366787113658885784786695300439320909747921877255461611266056864347219182717) (46749032387685027729877072454068382738670730263189824147972230961522010306559415784923136925742475378866893154197628569263130171949891735493919899648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (46749032387685027729877072454068382738670730263189824147972230961522010306559415784923136925742475378866893154197628569263130171949891735493919899648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345970856996 : Int) * 46749032387685027729877072454068382738670730263189824147972230961522010306559415784923136925742475378866893154197628569263130171949891735493919899648000000000000000000000 ≤ (99745982492379864626687759716958369678770143125064688787887420137267437242951681887481952344715114033459340198868200541479732260556048625251494104361433371365812236827523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41777851838241198885269376904615711791787125424003522948285664241792005872995950687447123759544950003550460861266191801848827746788281737909948449583720870609427888078848 rfl
  have hInt114 : (99745982492379864626687759716958369678770143125064688787887420137267437242951681887481952344715114033459340198868200541479732260556048625251494104361433371365812236827523 : Int) * 1099511627776 < ((2345970856996 : Int)+1) * 46749032387685027729877072454068382738670730263189824147972230961522010306559415784923136925742475378866893154197628569263130171949891735493919899648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4971180549443828844607695549452670946883604839186301199686566719730004433563465097476013166197525375316432292931436767414302425161609997583971450064279129390572111921151 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogP6) / ((1 : Rat) - (q11EdgeS000G016082F00LogY ^ 2))))) + ((q11EdgeS000G016082F00LogK : Rat) * L2.lo))) = N3.frac (2345970856996) 1099511627776 := root129_rdn_cert (2345970856996 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (46749032387685027729877072454068382738670730263189824147972230961522010306559415784923136925742475378866893154197628569263130171949891735493919899648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345970856998 : Int)-1) * 46749032387685027729877072454068382738670730263189824147972230961522010306559415784923136925742475378866893154197628569263130171949891735493919899648000000000000000000000 < (99745982492420139224839241035188842801143580863333627415561638496275868985623858001269213223311366787113658885784786695300439320909747921877255461611266056864347219182717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39311208422115675988634071157983101202184954134737127742137771974742714380813539700253769898184746488594124027417304817337485511055524207498623286079389383248221036347391 rfl
  have hInt118 : (99745982492420139224839241035188842801143580863333627415561638496275868985623858001269213223311366787113658885784786695300439320909747921877255461611266056864347219182717 : Int) * 1099511627776 ≤ (2345970856998 : Int) * 46749032387685027729877072454068382738670730263189824147972230961522010306559415784923136925742475378866893154197628569263130171949891735493919899648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7437823965569351741243001296085281536485776128452696405834458986779295925745876084669367027557728890272769126780323751925644660894367527995296613568610616751778963652608 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogP6) / ((1 : Rat) - (q11EdgeS000G016082F00LogY ^ 2))))) + ((q11EdgeS000G016082F00LogUp - q11EdgeS000G016082F00LogDown) / q11EdgeS000G016082F00LogDown)) + ((q11EdgeS000G016082F00LogK : Rat) * L2.hi))) = N3.frac (2345970856998) 1099511627776 := root129_rup_cert (2345970856998 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G016082F00LogPositive.lo = N3.frac (586492714249) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G016082F00LogPositive.hi = N3.frac (1172985428499) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345970856996 : Int) * 274877906944 = (586492714249 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogP6) / ((1 : Rat) - (q11EdgeS000G016082F00LogY ^ 2))))) + ((q11EdgeS000G016082F00LogK : Rat) * L2.lo))) = q11EdgeS000G016082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345970856998 : Int) * 549755813888 = (1172985428499 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082F00LogY * q11EdgeS000G016082F00LogP6) / ((1 : Rat) - (q11EdgeS000G016082F00LogY ^ 2))))) + ((q11EdgeS000G016082F00LogUp - q11EdgeS000G016082F00LogDown) / q11EdgeS000G016082F00LogDown)) + ((q11EdgeS000G016082F00LogK : Rat) * L2.hi))) = q11EdgeS000G016082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G016082F00LogValue : QI := ⟨((586492714249 : Rat) / 274877906944), ((1172985428499 : Rat) / 549755813888)⟩
theorem q11EdgeS000G016082F00LogValue_exact : logI q11EdgeS000G016082F00LogArgument = q11EdgeS000G016082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082F00LogArgument q11EdgeS000G016082F00LogK q11EdgeS000G016082F00LogPositive q11EdgeS000G016082F00LogValue q11EdgeS000G016082F00LogK_exact q11EdgeS000G016082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F00LogArgument = N3.frac (211208165544425363255618931234899269838534521) (25008009379714108465839870883494888025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt7 : (0 : Int) * 25008009379714108465839870883494888025000000 < (211208165544425363255618931234899269838534521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211208165544425363255618931234899269838534520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082F00LogPositive.lo = N3.frac (586492714249) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G016082F00LogPositive.hi = N3.frac (1172985428499) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G016082F00LogValue.lo = N3.frac (586492714249) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G016082F00LogValue.hi = N3.frac (1172985428499) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (586492714249 : Int) * 274877906944 = (586492714249 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G016082F00LogPositive.lo = q11EdgeS000G016082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1172985428499 : Int) * 549755813888 = (1172985428499 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G016082F00LogPositive.hi = q11EdgeS000G016082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082F00AtanMagnitude : Rat := ((14532280145666266201461 : Rat) / 144911394650000000000)
def q11EdgeS000G016082F00AtanReduced : Rat := ((144911394650000000000 : Rat) / 14532280145666266201461)
def q11EdgeS000G016082F00AtanRatio : Rat := ((144911394650000000000 : Rat) / 14532280145666266201461)
def q11EdgeS000G016082F00AtanDown : Rat := ((5481994629 : Rat) / 549755813888)
def q11EdgeS000G016082F00AtanUp : Rat := ((10963989259 : Rat) / 1099511627776)
def q11EdgeS000G016082F00AtanIndex : Nat := 0
theorem q11EdgeS000G016082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082F00AtanArgument = q11EdgeS000G016082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082F00AtanArgument = N3.frac (14532280145666266201461) (144911394650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (0 : Int) * 144911394650000000000 ≤ (14532280145666266201461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532280145666266201461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082F00AtanMagnitude = N3.frac (14532280145666266201461) (144911394650000000000) := rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532280145666266201461 : Int) * 144911394650000000000 = (14532280145666266201461 : Int) * 144911394650000000000 := rfl
  have hBridge11 : q11EdgeS000G016082F00AtanArgument = q11EdgeS000G016082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082F00AtanMagnitude = q11EdgeS000G016082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G016082F00AtanMagnitude = N3.frac (14532280145666266201461) (144911394650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (1 : Int) * 144911394650000000000 < (14532280145666266201461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14387368751016266201460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14532280145666266201461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532280145666266201461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 144911394650000000000 * (14532280145666266201461 : Int) = (144911394650000000000 : Int) * 1 * (14532280145666266201461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082F00AtanMagnitude) = N3.frac (144911394650000000000) (14532280145666266201461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082F00AtanReduced = N3.frac (144911394650000000000) (14532280145666266201461) := rfl
  have hInt14 : (14532280145666266201461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14532280145666266201461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (144911394650000000000 : Int) * 14532280145666266201461 = (144911394650000000000 : Int) * 14532280145666266201461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082F00AtanMagnitude) = q11EdgeS000G016082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082F00AtanIndex_exact : atIdx q11EdgeS000G016082F00AtanReduced = q11EdgeS000G016082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G016082F00AtanReduced = N3.frac (144911394650000000000) (14532280145666266201461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14532280145666266201461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14532280145666266201460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (144911394650000000000 : Int) * 8 < (1 : Int) * 14532280145666266201461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13372988988466266201460 rfl
  have hBridge13 : q11EdgeS000G016082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082F00AtanIndex]
theorem q11EdgeS000G016082F00AtanRatio_exact : (q11EdgeS000G016082F00AtanReduced - (q11EdgeS000G016082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082F00AtanReduced * ((q11EdgeS000G016082F00AtanIndex : Rat) / 4)) = q11EdgeS000G016082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G016082F00AtanReduced = N3.frac (144911394650000000000) (14532280145666266201461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14532280145666266201461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14532280145666266201461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((144911394650000000000 : Int) * 1 - (0 : Int) * 14532280145666266201461) * (14532280145666266201461 : Int) = (144911394650000000000 : Int) * 14532280145666266201461 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082F00AtanReduced - ((q11EdgeS000G016082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (144911394650000000000) (14532280145666266201461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14532280145666266201461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144911394650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14532280145666266201461 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082F00AtanReduced * ((q11EdgeS000G016082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082F00AtanReduced * ((q11EdgeS000G016082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14532280145666266201461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14532280145666266201461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (144911394650000000000 : Int) * 1 * (14532280145666266201461 : Int) = (144911394650000000000 : Int) * 14532280145666266201461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082F00AtanReduced - ((q11EdgeS000G016082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082F00AtanReduced * ((q11EdgeS000G016082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (144911394650000000000) (14532280145666266201461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082F00AtanRatio = N3.frac (144911394650000000000) (14532280145666266201461) := rfl
  have hInt35 : (14532280145666266201461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14532280145666266201461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (144911394650000000000 : Int) * 14532280145666266201461 = (144911394650000000000 : Int) * 14532280145666266201461 := rfl
  have hBridge38 : ((q11EdgeS000G016082F00AtanReduced - ((q11EdgeS000G016082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082F00AtanReduced * ((q11EdgeS000G016082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082F00AtanDown_exact : rdn q11EdgeS000G016082F00AtanRatio = q11EdgeS000G016082F00AtanDown := by
  have hBridge1 : q11EdgeS000G016082F00AtanRatio = N3.frac (144911394650000000000) (14532280145666266201461) := rfl
  have hInt2 : 0 < (14532280145666266201461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10963989258 : Int) * 14532280145666266201461 ≤ (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3580219912613132094062 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 < ((10963989258 : Int)+1) * 14532280145666266201461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10952060233053134107398 rfl
  have hBridge5 : (rdn q11EdgeS000G016082F00AtanRatio) = N3.frac (10963989258) 1099511627776 := root129_rdn_cert (10963989258 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10963989258 : Int) * 549755813888 = (5481994629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082F00AtanRatio) = q11EdgeS000G016082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082F00AtanUp_exact : rup q11EdgeS000G016082F00AtanRatio = q11EdgeS000G016082F00AtanUp := by
  have hBridge1 : q11EdgeS000G016082F00AtanRatio = N3.frac (144911394650000000000) (14532280145666266201461) := rfl
  have hInt2 : 0 < (14532280145666266201461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10963989259 : Int)-1) * 14532280145666266201461 < (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3580219912613132094061 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 ≤ (10963989259 : Int) * 14532280145666266201461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10952060233053134107399 rfl
  have hBridge5 : (rup q11EdgeS000G016082F00AtanRatio) = N3.frac (10963989259) 1099511627776 := root129_rup_cert (10963989259 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082F00AtanUp = N3.frac (10963989259) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10963989259 : Int) * 1099511627776 = (10963989259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082F00AtanRatio) = q11EdgeS000G016082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082F00AtanH0 : Rat := ((970833255392164523973331016823138293915152840683036152495977566079693799922289332860277021711933921956551062913678550773 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G016082F00AtanH1 : Rat := ((3212132617136725531137045700834164861008085054004768903164370229425673944778845577655541690668361 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G016082F00AtanH2 : Rat := ((2125586906555364827682976297207096958198683684936956815985268474185302213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G016082F00AtanH3 : Rat := ((1004704674101941656063341758979775528510768886551 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G016082F00AtanH4 : Rat := ((3324275533554218766813215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G016082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082F00AtanP1 : Rat := ((30052265112384847641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G016082F00AtanP2 : Rat := ((903138638385063459214267709290783264881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G016082F00AtanP3 : Rat := ((27141361793986197391729416134461474815799762854203730995721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G016082F00AtanP4 : Rat := ((815659400144026420344958445894573899224580676989501775805738962392853807944161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G016082F00AtanP5 : Rat := ((24512412534537077563343945336758674485918222631737697010062447449081990044535335567656209420574201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G016082F00AtanP6 : Rat := ((736653520032053655266454643827594749851009263743012131489463466840475372006386262815312326814443683814085470120309841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G016082F00AtanH6_exact : hsum (-q11EdgeS000G016082F00AtanDown ^ 2) 6 0 = q11EdgeS000G016082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5481994629 : Int) * (5481994629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00AtanDown ^ 2) = (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) := pow_two q11EdgeS000G016082F00AtanDown
  have hBridge8 : (q11EdgeS000G016082F00AtanDown ^ 2) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F00AtanDown ^ 2)) = N3.frac (-30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082F00AtanH5_exact : hsum (-q11EdgeS000G016082F00AtanDown ^ 2) 5 1 = q11EdgeS000G016082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5481994629 : Int) * (5481994629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00AtanDown ^ 2) = (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) := pow_two q11EdgeS000G016082F00AtanDown
  have hBridge8 : (q11EdgeS000G016082F00AtanDown ^ 2) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F00AtanDown ^ 2)) = N3.frac (-30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-30052265112384847641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH6)) = q11EdgeS000G016082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F00AtanDown ^ 2) 5 0 q11EdgeS000G016082F00AtanH6 q11EdgeS000G016082F00AtanH5 q11EdgeS000G016082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_82f4e027cb9e764b : q11EdgeS000G016082F00AtanH4 = N3.frac (3324275533554218766813215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanH4_exact : hsum (-q11EdgeS000G016082F00AtanDown ^ 2) 4 2 = q11EdgeS000G016082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5481994629 : Int) * (5481994629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00AtanDown ^ 2) = (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) := pow_two q11EdgeS000G016082F00AtanDown
  have hBridge8 : (q11EdgeS000G016082F00AtanDown ^ 2) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F00AtanDown ^ 2)) = N3.frac (-30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F00AtanH4 = N3.frac (3324275533554218766813215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_82f4e027cb9e764b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-30052265112384847641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-30052265112384847641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH5) = N3.frac (-30052265112384847641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-30052265112384847641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324275533554218766813215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH5)) = N3.frac (3324275533554218766813215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324275533554218766813215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324275533554218766813215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH5)) = q11EdgeS000G016082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F00AtanDown ^ 2) 4 1 q11EdgeS000G016082F00AtanH5 q11EdgeS000G016082F00AtanH4 q11EdgeS000G016082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fe14dfc557a3d5d4 : q11EdgeS000G016082F00AtanH3 = N3.frac (1004704674101941656063341758979775528510768886551) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanH3_exact : hsum (-q11EdgeS000G016082F00AtanDown ^ 2) 3 3 = q11EdgeS000G016082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5481994629 : Int) * (5481994629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00AtanDown ^ 2) = (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) := pow_two q11EdgeS000G016082F00AtanDown
  have hBridge8 : (q11EdgeS000G016082F00AtanDown ^ 2) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F00AtanDown ^ 2)) = N3.frac (-30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F00AtanH3 = N3.frac (1004704674101941656063341758979775528510768886551) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fe14dfc557a3d5d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F00AtanH4 = N3.frac (3324275533554218766813215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_82f4e027cb9e764b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-30052265112384847641 : Int) * (3324275533554218766813215 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-11100223293442885955937644667006786097819535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH4) = N3.frac (-11100223293442885955937644667006786097819535) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-11100223293442885955937644667006786097819535 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004704674101941656063341758979775528510768886551 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH4)) = N3.frac (1004704674101941656063341758979775528510768886551) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004704674101941656063341758979775528510768886551 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004704674101941656063341758979775528510768886551 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH4)) = q11EdgeS000G016082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F00AtanDown ^ 2) 3 2 q11EdgeS000G016082F00AtanH4 q11EdgeS000G016082F00AtanH3 q11EdgeS000G016082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2ab5f80efe64e0a2 : q11EdgeS000G016082F00AtanH2 = N3.frac (2125586906555364827682976297207096958198683684936956815985268474185302213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanH2_exact : hsum (-q11EdgeS000G016082F00AtanDown ^ 2) 2 4 = q11EdgeS000G016082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5481994629 : Int) * (5481994629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00AtanDown ^ 2) = (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) := pow_two q11EdgeS000G016082F00AtanDown
  have hBridge8 : (q11EdgeS000G016082F00AtanDown ^ 2) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F00AtanDown ^ 2)) = N3.frac (-30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F00AtanH2 = N3.frac (2125586906555364827682976297207096958198683684936956815985268474185302213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2ab5f80efe64e0a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F00AtanH3 = N3.frac (1004704674101941656063341758979775528510768886551) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fe14dfc557a3d5d4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-30052265112384847641 : Int) * (1004704674101941656063341758979775528510768886551 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-30193651225763769385701674845376231251575698304448600957797348976191 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH3) = N3.frac (-30193651225763769385701674845376231251575698304448600957797348976191) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-30193651225763769385701674845376231251575698304448600957797348976191 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125586906555364827682976297207096958198683684936956815985268474185302213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH3)) = N3.frac (2125586906555364827682976297207096958198683684936956815985268474185302213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125586906555364827682976297207096958198683684936956815985268474185302213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125586906555364827682976297207096958198683684936956815985268474185302213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH3)) = q11EdgeS000G016082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F00AtanDown ^ 2) 2 3 q11EdgeS000G016082F00AtanH3 q11EdgeS000G016082F00AtanH2 q11EdgeS000G016082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_89c93d5c2b1b152d : q11EdgeS000G016082F00AtanH1 = N3.frac (3212132617136725531137045700834164861008085054004768903164370229425673944778845577655541690668361) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanH1_exact : hsum (-q11EdgeS000G016082F00AtanDown ^ 2) 1 5 = q11EdgeS000G016082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5481994629 : Int) * (5481994629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00AtanDown ^ 2) = (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) := pow_two q11EdgeS000G016082F00AtanDown
  have hBridge8 : (q11EdgeS000G016082F00AtanDown ^ 2) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F00AtanDown ^ 2)) = N3.frac (-30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F00AtanH1 = N3.frac (3212132617136725531137045700834164861008085054004768903164370229425673944778845577655541690668361) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_89c93d5c2b1b152d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F00AtanH2 = N3.frac (2125586906555364827682976297207096958198683684936956815985268474185302213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2ab5f80efe64e0a2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-30052265112384847641 : Int) * (2125586906555364827682976297207096958198683684936956815985268474185302213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-63878701235215821614137319962707947879514690221975546265937862737063231981958175809545129533 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH2) = N3.frac (-63878701235215821614137319962707947879514690221975546265937862737063231981958175809545129533) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-63878701235215821614137319962707947879514690221975546265937862737063231981958175809545129533 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212132617136725531137045700834164861008085054004768903164370229425673944778845577655541690668361 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH2)) = N3.frac (3212132617136725531137045700834164861008085054004768903164370229425673944778845577655541690668361) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212132617136725531137045700834164861008085054004768903164370229425673944778845577655541690668361 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212132617136725531137045700834164861008085054004768903164370229425673944778845577655541690668361 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH2)) = q11EdgeS000G016082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F00AtanDown ^ 2) 1 4 q11EdgeS000G016082F00AtanH2 q11EdgeS000G016082F00AtanH1 q11EdgeS000G016082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_259069edd0366ab4 : q11EdgeS000G016082F00AtanH0 = N3.frac (970833255392164523973331016823138293915152840683036152495977566079693799922289332860277021711933921956551062913678550773) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanH0_exact : hsum (-q11EdgeS000G016082F00AtanDown ^ 2) 0 6 = q11EdgeS000G016082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5481994629 : Int) * (5481994629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F00AtanDown ^ 2) = (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) := pow_two q11EdgeS000G016082F00AtanDown
  have hBridge8 : (q11EdgeS000G016082F00AtanDown ^ 2) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F00AtanDown ^ 2)) = N3.frac (-30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F00AtanH0 = N3.frac (970833255392164523973331016823138293915152840683036152495977566079693799922289332860277021711933921956551062913678550773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_259069edd0366ab4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F00AtanH1 = N3.frac (3212132617136725531137045700834164861008085054004768903164370229425673944778845577655541690668361) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_89c93d5c2b1b152d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-30052265112384847641 : Int) * (3212132617136725531137045700834164861008085054004768903164370229425673944778845577655541690668361 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-32177286995443817224531244400350242011934941232453402268383400920784527401936604970498808430399432924250767481395467 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH1) = N3.frac (-32177286995443817224531244400350242011934941232453402268383400920784527401936604970498808430399432924250767481395467) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-32177286995443817224531244400350242011934941232453402268383400920784527401936604970498808430399432924250767481395467 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970833255392164523973331016823138293915152840683036152495977566079693799922289332860277021711933921956551062913678550773 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH1)) = N3.frac (970833255392164523973331016823138293915152840683036152495977566079693799922289332860277021711933921956551062913678550773) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970833255392164523973331016823138293915152840683036152495977566079693799922289332860277021711933921956551062913678550773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970833255392164523973331016823138293915152840683036152495977566079693799922289332860277021711933921956551062913678550773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082F00AtanDown ^ 2)) * q11EdgeS000G016082F00AtanH1)) = q11EdgeS000G016082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F00AtanDown ^ 2) 0 5 q11EdgeS000G016082F00AtanH1 q11EdgeS000G016082F00AtanH0 q11EdgeS000G016082F00AtanH1_exact hBridge33
theorem q11EdgeS000G016082F00AtanP0_exact : (q11EdgeS000G016082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G016082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9145fb1bd1ea39d1 : q11EdgeS000G016082F00AtanP1 = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanP1_exact : (q11EdgeS000G016082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G016082F00AtanP1 = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9145fb1bd1ea39d1
  have hBridge2 : q11EdgeS000G016082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5481994629 : Int) * (5481994629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F00AtanDown ^ 2) = (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) := pow_two q11EdgeS000G016082F00AtanDown
  have hBridge10 : (q11EdgeS000G016082F00AtanDown ^ 2) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (30052265112384847641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F00AtanP0 * (q11EdgeS000G016082F00AtanDown ^ 2)) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30052265112384847641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (30052265112384847641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F00AtanP0 * (q11EdgeS000G016082F00AtanDown ^ 2)) = q11EdgeS000G016082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F00AtanDown ^ 2) 0 q11EdgeS000G016082F00AtanP0 q11EdgeS000G016082F00AtanP1 q11EdgeS000G016082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cdfd63ae613b3387 : q11EdgeS000G016082F00AtanP2 = N3.frac (903138638385063459214267709290783264881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanP2_exact : (q11EdgeS000G016082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G016082F00AtanP2 = N3.frac (903138638385063459214267709290783264881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cdfd63ae613b3387
  have hBridge2 : q11EdgeS000G016082F00AtanP1 = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9145fb1bd1ea39d1
  have hBridge3 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5481994629 : Int) * (5481994629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F00AtanDown ^ 2) = (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) := pow_two q11EdgeS000G016082F00AtanDown
  have hBridge10 : (q11EdgeS000G016082F00AtanDown ^ 2) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30052265112384847641 : Int) * (30052265112384847641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (903138638385063459214267709290783264881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F00AtanP1 * (q11EdgeS000G016082F00AtanDown ^ 2)) = N3.frac (903138638385063459214267709290783264881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (903138638385063459214267709290783264881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (903138638385063459214267709290783264881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F00AtanP1 * (q11EdgeS000G016082F00AtanDown ^ 2)) = q11EdgeS000G016082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F00AtanDown ^ 2) 1 q11EdgeS000G016082F00AtanP1 q11EdgeS000G016082F00AtanP2 q11EdgeS000G016082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a0bdff3cc3197742 : q11EdgeS000G016082F00AtanP3 = N3.frac (27141361793986197391729416134461474815799762854203730995721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanP3_exact : (q11EdgeS000G016082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G016082F00AtanP3 = N3.frac (27141361793986197391729416134461474815799762854203730995721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0bdff3cc3197742
  have hBridge2 : q11EdgeS000G016082F00AtanP2 = N3.frac (903138638385063459214267709290783264881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cdfd63ae613b3387
  have hBridge3 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5481994629 : Int) * (5481994629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F00AtanDown ^ 2) = (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) := pow_two q11EdgeS000G016082F00AtanDown
  have hBridge10 : (q11EdgeS000G016082F00AtanDown ^ 2) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (903138638385063459214267709290783264881 : Int) * (30052265112384847641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (27141361793986197391729416134461474815799762854203730995721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F00AtanP2 * (q11EdgeS000G016082F00AtanDown ^ 2)) = N3.frac (27141361793986197391729416134461474815799762854203730995721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27141361793986197391729416134461474815799762854203730995721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (27141361793986197391729416134461474815799762854203730995721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F00AtanP2 * (q11EdgeS000G016082F00AtanDown ^ 2)) = q11EdgeS000G016082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F00AtanDown ^ 2) 2 q11EdgeS000G016082F00AtanP2 q11EdgeS000G016082F00AtanP3 q11EdgeS000G016082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eac92683546bf135 : q11EdgeS000G016082F00AtanP4 = N3.frac (815659400144026420344958445894573899224580676989501775805738962392853807944161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanP4_exact : (q11EdgeS000G016082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G016082F00AtanP4 = N3.frac (815659400144026420344958445894573899224580676989501775805738962392853807944161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_eac92683546bf135
  have hBridge2 : q11EdgeS000G016082F00AtanP3 = N3.frac (27141361793986197391729416134461474815799762854203730995721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0bdff3cc3197742
  have hBridge3 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5481994629 : Int) * (5481994629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F00AtanDown ^ 2) = (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) := pow_two q11EdgeS000G016082F00AtanDown
  have hBridge10 : (q11EdgeS000G016082F00AtanDown ^ 2) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27141361793986197391729416134461474815799762854203730995721 : Int) * (30052265112384847641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (815659400144026420344958445894573899224580676989501775805738962392853807944161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F00AtanP3 * (q11EdgeS000G016082F00AtanDown ^ 2)) = N3.frac (815659400144026420344958445894573899224580676989501775805738962392853807944161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (815659400144026420344958445894573899224580676989501775805738962392853807944161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (815659400144026420344958445894573899224580676989501775805738962392853807944161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F00AtanP3 * (q11EdgeS000G016082F00AtanDown ^ 2)) = q11EdgeS000G016082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F00AtanDown ^ 2) 3 q11EdgeS000G016082F00AtanP3 q11EdgeS000G016082F00AtanP4 q11EdgeS000G016082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f47a89969840d6f9 : q11EdgeS000G016082F00AtanP5 = N3.frac (24512412534537077563343945336758674485918222631737697010062447449081990044535335567656209420574201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanP5_exact : (q11EdgeS000G016082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G016082F00AtanP5 = N3.frac (24512412534537077563343945336758674485918222631737697010062447449081990044535335567656209420574201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f47a89969840d6f9
  have hBridge2 : q11EdgeS000G016082F00AtanP4 = N3.frac (815659400144026420344958445894573899224580676989501775805738962392853807944161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_eac92683546bf135
  have hBridge3 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5481994629 : Int) * (5481994629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F00AtanDown ^ 2) = (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) := pow_two q11EdgeS000G016082F00AtanDown
  have hBridge10 : (q11EdgeS000G016082F00AtanDown ^ 2) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (815659400144026420344958445894573899224580676989501775805738962392853807944161 : Int) * (30052265112384847641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (24512412534537077563343945336758674485918222631737697010062447449081990044535335567656209420574201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F00AtanP4 * (q11EdgeS000G016082F00AtanDown ^ 2)) = N3.frac (24512412534537077563343945336758674485918222631737697010062447449081990044535335567656209420574201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24512412534537077563343945336758674485918222631737697010062447449081990044535335567656209420574201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (24512412534537077563343945336758674485918222631737697010062447449081990044535335567656209420574201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F00AtanP4 * (q11EdgeS000G016082F00AtanDown ^ 2)) = q11EdgeS000G016082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F00AtanDown ^ 2) 4 q11EdgeS000G016082F00AtanP4 q11EdgeS000G016082F00AtanP5 q11EdgeS000G016082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fc477aa7f9fbe5da : q11EdgeS000G016082F00AtanP6 = N3.frac (736653520032053655266454643827594749851009263743012131489463466840475372006386262815312326814443683814085470120309841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanP6_exact : (q11EdgeS000G016082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G016082F00AtanP6 = N3.frac (736653520032053655266454643827594749851009263743012131489463466840475372006386262815312326814443683814085470120309841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fc477aa7f9fbe5da
  have hBridge2 : q11EdgeS000G016082F00AtanP5 = N3.frac (24512412534537077563343945336758674485918222631737697010062447449081990044535335567656209420574201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f47a89969840d6f9
  have hBridge3 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5481994629 : Int) * (5481994629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (30052265112384847641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F00AtanDown ^ 2) = (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanDown) := pow_two q11EdgeS000G016082F00AtanDown
  have hBridge10 : (q11EdgeS000G016082F00AtanDown ^ 2) = N3.frac (30052265112384847641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24512412534537077563343945336758674485918222631737697010062447449081990044535335567656209420574201 : Int) * (30052265112384847641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (736653520032053655266454643827594749851009263743012131489463466840475372006386262815312326814443683814085470120309841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F00AtanP5 * (q11EdgeS000G016082F00AtanDown ^ 2)) = N3.frac (736653520032053655266454643827594749851009263743012131489463466840475372006386262815312326814443683814085470120309841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (736653520032053655266454643827594749851009263743012131489463466840475372006386262815312326814443683814085470120309841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (736653520032053655266454643827594749851009263743012131489463466840475372006386262815312326814443683814085470120309841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F00AtanP5 * (q11EdgeS000G016082F00AtanDown ^ 2)) = q11EdgeS000G016082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F00AtanDown ^ 2) 5 q11EdgeS000G016082F00AtanP5 q11EdgeS000G016082F00AtanP6 q11EdgeS000G016082F00AtanP5_exact hBridge19
def q11EdgeS000G016082F00AtanSeries : QI := ⟨((20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859 : Rat) / (5005 * 2 ^ 507)), ((20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G016082F00AtanShifted : QI := ⟨((20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859 : Rat) / (5005 * 2 ^ 507)), ((20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G016082F00AtanPositive : QI := ⟨((62430407443940138137213991480893948491227529832767513174715146147096515152082485398043555282673565097181098955148723862581248403023802775447240882482547008180958848014719 : Rat) / (95462799072265625 * 2 ^ 507)), ((62430407443976516415564978364202669950666214395491103847217387948133264540658557303431909298104932812152807748372203761280437874672359854672487377014867340918469947631233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G016082F00AtanValue : QI := ⟨((858072600149 : Rat) / 549755813888), ((429036300075 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a1d8b3913a494f4a : q11EdgeS000G016082F00AtanSeries.lo = N3.frac (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2226f87ae5b934b0 : q11EdgeS000G016082F00AtanSeries.hi = N3.frac (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanSeries_exact : atser q11EdgeS000G016082F00AtanRatio = q11EdgeS000G016082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082F00AtanRatio q11EdgeS000G016082F00AtanDown q11EdgeS000G016082F00AtanUp q11EdgeS000G016082F00AtanH0 q11EdgeS000G016082F00AtanP6 q11EdgeS000G016082F00AtanSeries
    q11EdgeS000G016082F00AtanDown_exact q11EdgeS000G016082F00AtanUp_exact q11EdgeS000G016082F00AtanH0_exact q11EdgeS000G016082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F00AtanDown = N3.frac (5481994629) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G016082F00AtanUp = N3.frac (10963989259) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G016082F00AtanH0 = N3.frac (970833255392164523973331016823138293915152840683036152495977566079693799922289332860277021711933921956551062913678550773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_259069edd0366ab4
  have hBridge7 : q11EdgeS000G016082F00AtanP6 = N3.frac (736653520032053655266454643827594749851009263743012131489463466840475372006386262815312326814443683814085470120309841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fc477aa7f9fbe5da
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (5481994629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5481994629 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (5481994629 : Int) * (970833255392164523973331016823138293915152840683036152495977566079693799922289332860277021711933921956551062913678550773 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (5322102691714431209106142373463552770167091254338496879395773961353373997138590740124031840476938145368718098257026905970089798217 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanH0) = N3.frac (5322102691714431209106142373463552770167091254338496879395773961353373997138590740124031840476938145368718098257026905970089798217) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5481994629 : Int) * (736653520032053655266454643827594749851009263743012131489463466840475372006386262815312326814443683814085470120309841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4038330640249662046010521921334982420671831334068436941107080495311205589145786446452924594554272954291790781746478532177843989 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanP6) = N3.frac (4038330640249662046010521921334982420671831334068436941107080495311205589145786446452924594554272954291790781746478532177843989) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4038330640249662046010521921334982420671831334068436941107080495311205589145786446452924594554272954291790781746478532177843989 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4038330640249662046010521921334982420671831334068436941107080495311205589145786446452924594554272954291790781746478532177843989 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanP6) / (13 : Rat)) = N3.frac (4038330640249662046010521921334982420671831334068436941107080495311205589145786446452924594554272954291790781746478532177843989) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((5322102691714431209106142373463552770167091254338496879395773961353373997138590740124031840476938145368718098257026905970089798217 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4038330640249662046010521921334982420671831334068436941107080495311205589145786446452924594554272954291790781746478532177843989 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanH0) - ((q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanP6) / (13 : Rat))) = N3.frac (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((5322102691714431209106142373463552770167091254338496879395773961353373997138590740124031840476938145368718098257026905970089798217 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4038330640249662046010521921334982420671831334068436941107080495311205589145786446452924594554272954291790781746478532177843989 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (20910588915625801758267728428919686195185425792530058991365975590878189901136411672457254630660723521654565125883895315233117764149313362380380315806922389 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanH0) + ((q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanP6) / (13 : Rat))) = N3.frac (20910588915625801758267728428919686195185425792530058991365975590878189901136411672457254630660723521654565125883895315233117764149313362380380315806922389) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10963989259 : Int) * 549755813888 - (5481994629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G016082F00AtanUp - q11EdgeS000G016082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((20910588915625801758267728428919686195185425792530058991365975590878189901136411672457254630660723521654565125883895315233117764149313362380380315806922389 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanH0) + ((q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G016082F00AtanUp - q11EdgeS000G016082F00AtanDown)) = N3.frac (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082F00AtanSeries.lo = N3.frac (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1d8b3913a494f4a
  have hBridge52 : q11EdgeS000G016082F00AtanSeries.hi = N3.frac (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2226f87ae5b934b0
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanH0) - ((q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanP6) / (13 : Rat))) = q11EdgeS000G016082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanH0) + ((q11EdgeS000G016082F00AtanDown * q11EdgeS000G016082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G016082F00AtanUp - q11EdgeS000G016082F00AtanDown)) = q11EdgeS000G016082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_61f65dfcbedcf75e : q11EdgeS000G016082F00AtanShifted.lo = N3.frac (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9e1fc1c5c4f382b : q11EdgeS000G016082F00AtanShifted.hi = N3.frac (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanShifted_exact : atanS q11EdgeS000G016082F00AtanReduced = q11EdgeS000G016082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082F00AtanReduced q11EdgeS000G016082F00AtanRatio q11EdgeS000G016082F00AtanIndex q11EdgeS000G016082F00AtanSeries q11EdgeS000G016082F00AtanShifted
    q11EdgeS000G016082F00AtanIndex_exact q11EdgeS000G016082F00AtanRatio_exact q11EdgeS000G016082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F00AtanSeries.lo = N3.frac (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1d8b3913a494f4a
  have hBridge5 : q11EdgeS000G016082F00AtanSeries.hi = N3.frac (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2226f87ae5b934b0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082F00AtanSeries.lo) = N3.frac (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082F00AtanSeries.hi) = N3.frac (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082F00AtanShifted.lo = N3.frac (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61f65dfcbedcf75e
  have hBridge17 : q11EdgeS000G016082F00AtanShifted.hi = N3.frac (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9e1fc1c5c4f382b
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082F00AtanSeries.lo) = q11EdgeS000G016082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082F00AtanSeries.hi) = q11EdgeS000G016082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b4d761b35dd184eb : q11EdgeS000G016082F00AtanPositive.lo = N3.frac (62430407443940138137213991480893948491227529832767513174715146147096515152082485398043555282673565097181098955148723862581248403023802775447240882482547008180958848014719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df8a9174cd726105 : q11EdgeS000G016082F00AtanPositive.hi = N3.frac (62430407443976516415564978364202669950666214395491103847217387948133264540658557303431909298104932812152807748372203761280437874672359854672487377014867340918469947631233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G016082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F00AtanPositive_exact : atanP q11EdgeS000G016082F00AtanMagnitude = q11EdgeS000G016082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082F00AtanMagnitude q11EdgeS000G016082F00AtanReduced q11EdgeS000G016082F00AtanShifted q11EdgeS000G016082F00AtanPositive
    q11EdgeS000G016082F00AtanReduced_exact q11EdgeS000G016082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F00AtanMagnitude = N3.frac (14532280145666266201461) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (1 : Int) * 144911394650000000000 < (14532280145666266201461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14387368751016266201460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082F00AtanShifted.lo = N3.frac (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61f65dfcbedcf75e
  have hBridge24 : q11EdgeS000G016082F00AtanShifted.hi = N3.frac (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9e1fc1c5c4f382b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (20910588917533071227790621631808467217538306329672604609534698809878443878544246822944672468637057999905636575548804225177287704040880393419789235235387029 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62430407443940138137213991480893948491227529832767513174715146147096515152082485398043555282673565097181098955148723862581248403023802775447240882482547008180958848014719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082F00AtanShifted.hi) = N3.frac (62430407443940138137213991480893948491227529832767513174715146147096515152082485398043555282673565097181098955148723862581248403023802775447240882482547008180958848014719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (20910588915625801758267725319405093202945650364428179563429511673568062668439967020005273241032419879399001357131957508442942959470411417591910538867050859 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62430407443976516415564978364202669950666214395491103847217387948133264540658557303431909298104932812152807748372203761280437874672359854672487377014867340918469947631233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082F00AtanShifted.lo) = N3.frac (62430407443976516415564978364202669950666214395491103847217387948133264540658557303431909298104932812152807748372203761280437874672359854672487377014867340918469947631233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082F00AtanPositive.lo = N3.frac (62430407443940138137213991480893948491227529832767513174715146147096515152082485398043555282673565097181098955148723862581248403023802775447240882482547008180958848014719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b4d761b35dd184eb
  have hBridge46 : q11EdgeS000G016082F00AtanPositive.hi = N3.frac (62430407443976516415564978364202669950666214395491103847217387948133264540658557303431909298104932812152807748372203761280437874672359854672487377014867340918469947631233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df8a9174cd726105
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62430407443940138137213991480893948491227529832767513174715146147096515152082485398043555282673565097181098955148723862581248403023802775447240882482547008180958848014719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62430407443940138137213991480893948491227529832767513174715146147096515152082485398043555282673565097181098955148723862581248403023802775447240882482547008180958848014719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082F00AtanShifted.hi) = q11EdgeS000G016082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62430407443976516415564978364202669950666214395491103847217387948133264540658557303431909298104932812152807748372203761280437874672359854672487377014867340918469947631233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62430407443976516415564978364202669950666214395491103847217387948133264540658557303431909298104932812152807748372203761280437874672359854672487377014867340918469947631233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082F00AtanShifted.lo) = q11EdgeS000G016082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082F00AtanValue_exact : atanI q11EdgeS000G016082F00AtanArgument = q11EdgeS000G016082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082F00AtanArgument q11EdgeS000G016082F00AtanMagnitude q11EdgeS000G016082F00AtanPositive q11EdgeS000G016082F00AtanValue
    q11EdgeS000G016082F00AtanMagnitude_exact q11EdgeS000G016082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F00AtanArgument = N3.frac (14532280145666266201461) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (0 : Int) * 144911394650000000000 ≤ (14532280145666266201461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532280145666266201461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082F00AtanPositive.lo = N3.frac (62430407443940138137213991480893948491227529832767513174715146147096515152082485398043555282673565097181098955148723862581248403023802775447240882482547008180958848014719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b4d761b35dd184eb
  have hBridge10 : q11EdgeS000G016082F00AtanPositive.hi = N3.frac (62430407443976516415564978364202669950666214395491103847217387948133264540658557303431909298104932812152807748372203761280437874672359854672487377014867340918469947631233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df8a9174cd726105
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1716145200298 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62430407443940138137213991480893948491227529832767513174715146147096515152082485398043555282673565097181098955148723862581248403023802775447240882482547008180958848014719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4675646528370648927903668085407353435547932649403668401033889714432692542112940261794844220725912648056531141228408618032777957801658607793557733750451749133473697234944 rfl
  have hInt13 : (62430407443940138137213991480893948491227529832767513174715146147096515152082485398043555282673565097181098955148723862581248403023802775447240882482547008180958848014719 : Int) * 1099511627776 < ((1716145200298 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35322693297118096334342460900486527806747705632934073960694316577855270473036952675682613816605997280020099361843950159802017864981926334178877033302348250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G016082F00AtanPositive.lo) = N3.frac (1716145200298) 1099511627776 := root129_rdn_cert (1716145200298 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1716145200300 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62430407443976516415564978364202669950666214395491103847217387948133264540658557303431909298104932812152807748372203761280437874672359854672487377014867340918469947631233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4675646748263912788454835704323895017670246645536331706371928051194289024534036264606325281951143745380882200117450784344378515617039823890535857180423023354471207927807 rfl
  have hInt17 : (62430407443976516415564978364202669950666214395491103847217387948133264540658557303431909298104932812152807748372203761280437874672359854672487377014867340918469947631233 : Int) * 1099511627776 ≤ (1716145200300 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35322693077224832473791293281569986224625391636801410655356278241093673990615856672871132755380766182695748302954907993490417307166545118081898909872376976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G016082F00AtanPositive.hi) = N3.frac (1716145200300) 1099511627776 := root129_rup_cert (1716145200300 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082F00AtanValue.lo = N3.frac (858072600149) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G016082F00AtanValue.hi = N3.frac (429036300075) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716145200298 : Int) * 549755813888 = (858072600149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082F00AtanPositive.lo) = q11EdgeS000G016082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716145200300 : Int) * 274877906944 = (429036300075 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082F00AtanPositive.hi) = q11EdgeS000G016082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082F00 : EV := ⟨⟨((65811001231 : Rat) / 274877906944), ((4113187577 : Rat) / 17179869184)⟩, ⟨((586492714249 : Rat) / 549755813888), ((1172985428499 : Rat) / 1099511627776)⟩, ⟨((858072600149 : Rat) / 549755813888), ((429036300075 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G016082F00AtU_exact : edge q11EdgeS000G016082F00U q11EdgeS000G016082Y = q11EdgeS000G016082F00 := by
  refine q11Edge082_exact q11EdgeS000G016082F00U q11EdgeS000G016082Y q11EdgeS000G016082F00LogArgument q11EdgeS000G016082F00AtanArgument q11EdgeS000G016082F00LogValue q11EdgeS000G016082F00AtanValue q11EdgeS000G016082F00
    q11EdgeS000G016082F00LogArgument_exact q11EdgeS000G016082F00AtanArgument_exact q11EdgeS000G016082F00LogValue_exact q11EdgeS000G016082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F00U = N3.frac (14532280145666266201461) (5000800873831521445000) := rfl
  have hBridge5 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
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
  have hInt17 : 0 < (5000800873831521445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000800873831521444999 rfl
  have hInt18 : (0 : Int) * 5000800873831521445000 ≤ (14532280145666266201461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532280145666266201461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082F00LogValue.lo = N3.frac (586492714249) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G016082F00LogValue.hi = N3.frac (1172985428499) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (586492714249 : Int) * (549755813888 : Int) = (586492714249 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.lo) = N3.frac (586492714249) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1172985428499 : Int) * (1099511627776 : Int) = (1172985428499 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.hi) = N3.frac (1172985428499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082F00AtanValue.lo = N3.frac (858072600149) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G016082F00AtanValue.hi = N3.frac (429036300075) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((586492714249 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36736900361 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.lo) - (1 : Rat)) = N3.frac (36736900361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749219354485069672985300828160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532280145666266201461 : Int) * (36736900361 : Int) * (2749219354485069672985300828160000 : Int) = (533870927729480187401974709627421 : Int) * 5000800873831521445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.lo) - (1 : Rat))) = N3.frac (533870927729480187401974709627421) (2749219354485069672985300828160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (858072600149 : Int) * (4295655241382921364039532544 : Int) = (194288276872724043441953125 : Int) * 1000160174766304289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082F00AtanValue.lo) = N3.frac (194288276872724043441953125) (4295655241382921364039532544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749219354485069672985300828160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749219354485069672985300828160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((533870927729480187401974709627421 : Int) * 4295655241382921364039532544 + (194288276872724043441953125 : Int) * 2749219354485069672985300828160000) * (2749219354485069672985300828160000 : Int) = (658215424928023575204824709627421 : Int) * 2749219354485069672985300828160000 * 4295655241382921364039532544 := rfl
  have hBridge57 : ((q11EdgeS000G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F00AtanValue.lo)) = N3.frac (658215424928023575204824709627421) (2749219354485069672985300828160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1172985428499 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73473800723 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.hi) - (1 : Rat)) = N3.frac (73473800723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532280145666266201461 : Int) * (73473800723 : Int) * (5498438708970139345970601656320000 : Int) = (1067741855473492654949615685456303 : Int) * 5000800873831521445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.hi) - (1 : Rat))) = N3.frac (1067741855473492654949615685456303) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147827620691460682019766272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (429036300075 : Int) * (2147827620691460682019766272 : Int) = (97144138436475233748046875 : Int) * 1000160174766304289 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082F00AtanValue.hi) = N3.frac (97144138436475233748046875) (2147827620691460682019766272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147827620691460682019766272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1067741855473492654949615685456303 : Int) * 2147827620691460682019766272 + (97144138436475233748046875 : Int) * 5498438708970139345970601656320000) * (5498438708970139345970601656320000 : Int) = (1316430849870869253344615685456303 : Int) * 5498438708970139345970601656320000 * 2147827620691460682019766272 := rfl
  have hBridge77 : ((q11EdgeS000G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F00AtanValue.hi)) = N3.frac (1316430849870869253344615685456303) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749219354485069672985300828160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (263244004924 : Int) * 2749219354485069672985300828160000 ≤ (658215424928023575204824709627421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658946332134368103419884335005696 rfl
  have hInt80 : (658215424928023575204824709627421 : Int) * 1099511627776 < ((263244004924 : Int)+1) * 2749219354485069672985300828160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2090273022350701569565416493154303 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F00AtanValue.lo))) = N3.frac (263244004924) 1099511627776 := root129_rdn_cert (263244004924 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498438708970139345970601656320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((263244004928 : Int)-1) * 5498438708970139345970601656320000 < (1316430849870869253344615685456303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1119651062446504587745280160432127 rfl
  have hInt84 : (1316430849870869253344615685456303 : Int) * 1099511627776 ≤ (263244004928 : Int) * 5498438708970139345970601656320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4378787646523634758225321495887872 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F00AtanValue.hi))) = N3.frac (263244004928) 1099511627776 := root129_rup_cert (263244004928 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082F00.g.lo = N3.frac (65811001231) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (263244004924 : Int) * 274877906944 = (65811001231 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F00AtanValue.lo))) = q11EdgeS000G016082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082F00.g.hi = N3.frac (4113187577) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (263244004928 : Int) * 17179869184 = (4113187577 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F00AtanValue.hi))) = q11EdgeS000G016082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082F00.l.lo = N3.frac (586492714249) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (586492714249 : Int) * 549755813888 = (586492714249 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.lo) = q11EdgeS000G016082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082F00.l.hi = N3.frac (1172985428499) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1172985428499 : Int) * 1099511627776 = (1172985428499 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F00LogValue.hi) = q11EdgeS000G016082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082F00.a.lo = N3.frac (858072600149) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (858072600149 : Int) * 549755813888 = (858072600149 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G016082F00AtanValue.lo = q11EdgeS000G016082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082F00.a.hi = N3.frac (429036300075) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (429036300075 : Int) * 274877906944 = (429036300075 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G016082F00AtanValue.hi = q11EdgeS000G016082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082F00_exact : edge (q11EdgeS000G016082X + frequencyEdge 0) q11EdgeS000G016082Y = q11EdgeS000G016082F00 := by
  rw [q11EdgeS000G016082F00U_exact]
  exact q11EdgeS000G016082F00AtU_exact

end Li2Lean.P0.Q11Data
end
