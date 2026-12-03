/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G022.Coordinates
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
def q11EdgeS003G022082F01U : Rat := ((19671240571434363873229 : Rat) / 5103156446461967605000)
def q11EdgeS003G022082F01LogArgument : Rat := ((389662519223701380119369183121884498782886441 : Rat) / 26042205717066336838811277728069436025000000)
def q11EdgeS003G022082F01AtanArgument : Rat := ((19671240571434363873229 : Rat) / 1644631753450000000000)
theorem q11EdgeS003G022082F01U_exact : q11EdgeS003G022082X + frequencyEdge 1 = q11EdgeS003G022082F01U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 2 + (3 : Int) * 5103156446461967605000) * (5103156446461967605000 : Int) = (19671240571434363873229 : Int) * 5103156446461967605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G022082X + frequencyEdge 1) = N3.frac (19671240571434363873229) (5103156446461967605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082F01U = N3.frac (19671240571434363873229) (5103156446461967605000) := rfl
  have hInt9 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19671240571434363873229 : Int) * 5103156446461967605000 = (19671240571434363873229 : Int) * 5103156446461967605000 := rfl
  have hBridge12 : (q11EdgeS003G022082X + frequencyEdge 1) = q11EdgeS003G022082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082F01LogArgument_exact : q11EdgeS003G022082F01U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082F01LogArgument := by
  have hBridge1 : q11EdgeS003G022082F01U = N3.frac (19671240571434363873229) (5103156446461967605000) := rfl
  have hInt2 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19671240571434363873229 : Int) * (19671240571434363873229 : Int) * (26042205717066336838811277728069436025000000 : Int) = (386957705619245358532466683121884498782886441 : Int) * 5103156446461967605000 * 5103156446461967605000 := rfl
  have hBridge6 : (q11EdgeS003G022082F01U * q11EdgeS003G022082F01U) = N3.frac (386957705619245358532466683121884498782886441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01U ^ 2) = (q11EdgeS003G022082F01U * q11EdgeS003G022082F01U) := pow_two q11EdgeS003G022082F01U
  have hBridge8 : (q11EdgeS003G022082F01U ^ 2) = N3.frac (386957705619245358532466683121884498782886441) (26042205717066336838811277728069436025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt10 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (328926350690000000 : Int) * (328926350690000000 : Int) * (1041688228682653473552451109122777441 : Int) = (108192544178240863476100000000000000 : Int) * 1020631289292393521 * 1020631289292393521 := rfl
  have hBridge14 : (q11EdgeS003G022082Y * q11EdgeS003G022082Y) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G022082Y ^ 2) = (q11EdgeS003G022082Y * q11EdgeS003G022082Y) := pow_two q11EdgeS003G022082Y
  have hBridge16 : (q11EdgeS003G022082Y ^ 2) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := hBridge15.trans hBridge14
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((386957705619245358532466683121884498782886441 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 26042205717066336838811277728069436025000000) * (26042205717066336838811277728069436025000000 : Int) = (389662519223701380119369183121884498782886441 : Int) * 26042205717066336838811277728069436025000000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082F01U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (389662519223701380119369183121884498782886441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082F01LogArgument = N3.frac (389662519223701380119369183121884498782886441) (26042205717066336838811277728069436025000000) := rfl
  have hInt23 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (389662519223701380119369183121884498782886441 : Int) * 26042205717066336838811277728069436025000000 = (389662519223701380119369183121884498782886441 : Int) * 26042205717066336838811277728069436025000000 := rfl
  have hBridge26 : ((q11EdgeS003G022082F01U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082F01AtanArgument_exact : q11EdgeS003G022082F01U / q11EdgeS003G022082Y = q11EdgeS003G022082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G022082F01U = N3.frac (19671240571434363873229) (5103156446461967605000) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19671240571434363873229 : Int) * 1020631289292393521 * (1644631753450000000000 : Int) = (19671240571434363873229 : Int) * 5103156446461967605000 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082F01U / q11EdgeS003G022082Y) = N3.frac (19671240571434363873229) (1644631753450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082F01AtanArgument = N3.frac (19671240571434363873229) (1644631753450000000000) := rfl
  have hInt10 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19671240571434363873229 : Int) * 1644631753450000000000 = (19671240571434363873229 : Int) * 1644631753450000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082F01U / q11EdgeS003G022082Y) = q11EdgeS003G022082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082F01LogK : Int := 4
def q11EdgeS003G022082F01LogDown : Rat := ((514115523001 : Rat) / 549755813888)
def q11EdgeS003G022082F01LogUp : Rat := ((1028231046003 : Rat) / 1099511627776)
def q11EdgeS003G022082F01LogY : Rat := ((-35640290887 : Rat) / 1063871336889)
theorem q11EdgeS003G022082F01LogK_exact : logRed q11EdgeS003G022082F01LogArgument = q11EdgeS003G022082F01LogK := by
  have hBridge1 : q11EdgeS003G022082F01LogArgument = N3.frac (389662519223701380119369183121884498782886441) (26042205717066336838811277728069436025000000) := rfl
  have hInt2 : (26042205717066336838811277728069436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6169885230752029079229328948260452395436839 : Int) * 389662519223701380119369183121884498782886441 + (92318333111100800014011941464590849417722301 : Int) * 26042205717066336838811277728069436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082F01LogArgument.num = (389662519223701380119369183121884498782886441 : Int) ∧ q11EdgeS003G022082F01LogArgument.den = (26042205717066336838811277728069436025000000 : Nat) := N3.canonical hInt2 (-6169885230752029079229328948260452395436839) (92318333111100800014011941464590849417722301) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 389662519223701380119369183121884498782886441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (389662519223701380119369183121884498782886441 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 389662519223701380119369183121884498782886441 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26042205717066336838811277728069436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26042205717066336838811277728069436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26042205717066336838811277728069436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (416675291473061389420980443649110976400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (389662519223701380119369183121884498782886441 : Int) * 1 * (416675291473061389420980443649110976400000000 : Int) = (389662519223701380119369183121884498782886441 : Int) * 26042205717066336838811277728069436025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082F01LogArgument / pow2z (4 : Int)) = N3.frac (389662519223701380119369183121884498782886441) (416675291473061389420980443649110976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (416675291473061389420980443649110976400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416675291473061389420980443649110976399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (389662519223701380119369183121884498782886441 : Int) * 3 ≤ (4 : Int) * 416675291473061389420980443649110976400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 497713608221141417325814225230790409251340677 rfl
  have hBridge42 : (q11EdgeS003G022082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (416675291473061389420980443649110976400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416675291473061389420980443649110976399999999 rfl
  have hInt45 : (2 : Int) * 416675291473061389420980443649110976400000000 ≤ (389662519223701380119369183121884498782886441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 335636974724981361516146662067431543548659323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G022082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G022082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 389662519223701380119369183121884498782886441 : Int) - (Nat.log2 26042205717066336838811277728069436025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G022082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G022082F01LogDown_exact : rdn (q11EdgeS003G022082F01LogArgument / pow2z q11EdgeS003G022082F01LogK) = q11EdgeS003G022082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G022082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G022082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F01LogArgument = N3.frac (389662519223701380119369183121884498782886441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (416675291473061389420980443649110976400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (389662519223701380119369183121884498782886441 : Int) * 1 * (416675291473061389420980443649110976400000000 : Int) = (389662519223701380119369183121884498782886441 : Int) * 26042205717066336838811277728069436025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F01LogArgument / pow2z q11EdgeS003G022082F01LogK) = N3.frac (389662519223701380119369183121884498782886441) (416675291473061389420980443649110976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (416675291473061389420980443649110976400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1028231046002 : Int) * 416675291473061389420980443649110976400000000 ≤ (389662519223701380119369183121884498782886441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 414652485291157022923253544281825202869385216 rfl
  have hInt18 : (389662519223701380119369183121884498782886441 : Int) * 1099511627776 < ((1028231046002 : Int)+1) * 416675291473061389420980443649110976400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2022806181904366497726899367285773530614783 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082F01LogArgument / pow2z q11EdgeS003G022082F01LogK)) = N3.frac (1028231046002) 1099511627776 := root129_rdn_cert (1028231046002 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082F01LogDown = N3.frac (514115523001) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1028231046002 : Int) * 549755813888 = (514115523001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082F01LogArgument / pow2z q11EdgeS003G022082F01LogK)) = q11EdgeS003G022082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082F01LogUp_exact : rup (q11EdgeS003G022082F01LogArgument / pow2z q11EdgeS003G022082F01LogK) = q11EdgeS003G022082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G022082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G022082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F01LogArgument = N3.frac (389662519223701380119369183121884498782886441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (416675291473061389420980443649110976400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (389662519223701380119369183121884498782886441 : Int) * 1 * (416675291473061389420980443649110976400000000 : Int) = (389662519223701380119369183121884498782886441 : Int) * 26042205717066336838811277728069436025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F01LogArgument / pow2z q11EdgeS003G022082F01LogK) = N3.frac (389662519223701380119369183121884498782886441) (416675291473061389420980443649110976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (416675291473061389420980443649110976400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1028231046003 : Int)-1) * 416675291473061389420980443649110976400000000 < (389662519223701380119369183121884498782886441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 414652485291157022923253544281825202869385215 rfl
  have hInt18 : (389662519223701380119369183121884498782886441 : Int) * 1099511627776 ≤ (1028231046003 : Int) * 416675291473061389420980443649110976400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2022806181904366497726899367285773530614784 rfl
  have hBridge19 : (rup (q11EdgeS003G022082F01LogArgument / pow2z q11EdgeS003G022082F01LogK)) = N3.frac (1028231046003) 1099511627776 := root129_rup_cert (1028231046003 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082F01LogUp = N3.frac (1028231046003) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1028231046003 : Int) * 1099511627776 = (1028231046003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082F01LogArgument / pow2z q11EdgeS003G022082F01LogK)) = q11EdgeS003G022082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082F01LogY_exact : logCoordinate q11EdgeS003G022082F01LogDown = q11EdgeS003G022082F01LogY := by
  have hBridge1 : q11EdgeS003G022082F01LogDown = N3.frac (514115523001) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((514115523001 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-35640290887 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082F01LogDown - (1 : Rat)) = N3.frac (-35640290887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((514115523001 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1063871336889 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082F01LogDown + (1 : Rat)) = N3.frac (1063871336889) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-35640290887 : Int) * 549755813888 * (1063871336889 : Int) = (-35640290887 : Int) * 549755813888 * (1063871336889 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082F01LogDown - (1 : Rat)) / (q11EdgeS003G022082F01LogDown + (1 : Rat))) = N3.frac (-35640290887) (1063871336889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082F01LogDown = ((q11EdgeS003G022082F01LogDown - (1 : Rat)) / (q11EdgeS003G022082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082F01LogDown = N3.frac (-35640290887) (1063871336889) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt23 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-35640290887 : Int) * 1063871336889 = (-35640290887 : Int) * 1063871336889 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082F01LogDown = q11EdgeS003G022082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082F01LogH0 : Rat := ((715343043394873865891226398563916052416487689175730671899237437369964021899395454451404381718904982189004415949197671712332 : Rat) / 715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385)
def q11EdgeS003G022082F01LogH1 : Rat := ((210739001622304211803686094641451105137123693723673051840963137740318359510419198279751528433775563 : Rat) / 631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185)
def q11EdgeS003G022082F01LogH2 : Rat := ((111730999535116141664384376116160093994594110965217453871999230628877298272 : Rat) / 558207128802032373448331142480773802950199067854018123680484116307060611985)
def q11EdgeS003G022082F01LogH3 : Rat := ((14103548352783184590599137724199717791027112047575 : Rat) / 98638658655232122611091276412027768221289791866157)
def q11EdgeS003G022082F01LogH4 : Rat := ((1384608501000495470155828 : Rat) / 12450044435993869454181531)
def q11EdgeS003G022082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082F01LogP1 : Rat := ((1270230334509975246769 : Rat) / 1131822221453988132198321)
def q11EdgeS003G022082F01LogP2 : Rat := ((1613485102709323612330313334009102444939361 : Rat) / 1281021540977040553390795797558802184692075219041)
def q11EdgeS003G022082F01LogP3 : Rat := ((2049497721741325900416713044258265791325924272226725861216174609 : Rat) / 1449888646239045125839821149300711176494023552867579542027231470927430161)
def q11EdgeS003G022082F01LogP4 : Rat := ((2603334176664916566486708121840598093054173406668690204854890373983022098678967088321 : Rat) / 1641016188447191589648867151798802523845790874271405199315250890580790485617746479898648128959681)
def q11EdgeS003G022082F01LogP5 : Rat := ((3306834042066327965497406731584950780294101297434541094206538498724724951042799715563177838990531392884849 : Rat) / 1857338587850256800509249891822700035091600268868919959884678141577976048827055717413666320573600481903181476089304895601)
def q11EdgeS003G022082F01LogP6 : Rat := ((4200440911422885328394216759665226094796133929937313888784960023361216695761669529704623613347315542270635365750458159576302881 : Rat) / 2102177086492890943730738370271319877977737566679157895481807300438850336548748779437505794892491252476046934889457645643603998072860043532485921)
theorem q11EdgeS003G022082F01LogH6_exact : hsum (q11EdgeS003G022082F01LogY ^ 2) 6 0 = q11EdgeS003G022082F01LogH6 := by
  have hBridge1 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt2 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge6 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge8 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082F01LogH5_exact : hsum (q11EdgeS003G022082F01LogY ^ 2) 5 1 = q11EdgeS003G022082F01LogH5 := by
  have hBridge1 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt2 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge6 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge8 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1270230334509975246769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1131822221453988132198321 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH6)) = q11EdgeS003G022082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F01LogY ^ 2) 5 0 q11EdgeS003G022082F01LogH6 q11EdgeS003G022082F01LogH5 q11EdgeS003G022082F01LogH6_exact hBridge32
theorem q11EdgeS003G022082F01LogH4_exact : hsum (q11EdgeS003G022082F01LogY ^ 2) 4 2 = q11EdgeS003G022082F01LogH4 := by
  have hBridge1 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt2 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge6 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge8 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F01LogH4 = N3.frac (1384608501000495470155828) (12450044435993869454181531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12450044435993869454181531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1270230334509975246769 : Int) * (1 : Int) * (12450044435993869454181531 : Int) = (1270230334509975246769 : Int) * 1131822221453988132198321 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH5) = N3.frac (1270230334509975246769) (12450044435993869454181531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12450044435993869454181531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12450044435993869454181531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12450044435993869454181531 + (1270230334509975246769 : Int) * 9) * (12450044435993869454181531 : Int) = (1384608501000495470155828 : Int) * 9 * 12450044435993869454181531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH5)) = N3.frac (1384608501000495470155828) (12450044435993869454181531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12450044435993869454181531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12450044435993869454181531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1384608501000495470155828 : Int) * 12450044435993869454181531 = (1384608501000495470155828 : Int) * 12450044435993869454181531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH5)) = q11EdgeS003G022082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F01LogY ^ 2) 4 1 q11EdgeS003G022082F01LogH5 q11EdgeS003G022082F01LogH4 q11EdgeS003G022082F01LogH5_exact hBridge32
theorem q11EdgeS003G022082F01LogH3_exact : hsum (q11EdgeS003G022082F01LogY ^ 2) 3 3 = q11EdgeS003G022082F01LogH3 := by
  have hBridge1 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt2 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge6 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge8 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F01LogH3 = N3.frac (14103548352783184590599137724199717791027112047575) (98638658655232122611091276412027768221289791866157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F01LogH4 = N3.frac (1384608501000495470155828) (12450044435993869454181531) := rfl
  have hInt19 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12450044435993869454181531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14091236950747446087298753773146824031612827409451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1270230334509975246769 : Int) * (1384608501000495470155828 : Int) * (14091236950747446087298753773146824031612827409451 : Int) = (1758771719391214757197707293270537059183519732 : Int) * 1131822221453988132198321 * 12450044435993869454181531 := rfl
  have hBridge23 : ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH4) = N3.frac (1758771719391214757197707293270537059183519732) (14091236950747446087298753773146824031612827409451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14091236950747446087298753773146824031612827409451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98638658655232122611091276412027768221289791866157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14091236950747446087298753773146824031612827409451 + (1758771719391214757197707293270537059183519732 : Int) * 7) * (98638658655232122611091276412027768221289791866157 : Int) = (14103548352783184590599137724199717791027112047575 : Int) * 7 * 14091236950747446087298753773146824031612827409451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH4)) = N3.frac (14103548352783184590599137724199717791027112047575) (98638658655232122611091276412027768221289791866157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98638658655232122611091276412027768221289791866157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98638658655232122611091276412027768221289791866157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14103548352783184590599137724199717791027112047575 : Int) * 98638658655232122611091276412027768221289791866157 = (14103548352783184590599137724199717791027112047575 : Int) * 98638658655232122611091276412027768221289791866157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH4)) = q11EdgeS003G022082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F01LogY ^ 2) 3 2 q11EdgeS003G022082F01LogH4 q11EdgeS003G022082F01LogH3 q11EdgeS003G022082F01LogH4_exact hBridge32
theorem q11EdgeS003G022082F01LogH2_exact : hsum (q11EdgeS003G022082F01LogY ^ 2) 2 4 = q11EdgeS003G022082F01LogH2 := by
  have hBridge1 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt2 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge6 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge8 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F01LogH2 = N3.frac (111730999535116141664384376116160093994594110965217453871999230628877298272) (558207128802032373448331142480773802950199067854018123680484116307060611985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F01LogH3 = N3.frac (14103548352783184590599137724199717791027112047575) (98638658655232122611091276412027768221289791866157) := rfl
  have hInt19 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98638658655232122611091276412027768221289791866157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111641425760406474689666228496154760590039813570803624736096823261412122397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1270230334509975246769 : Int) * (14103548352783184590599137724199717791027112047575 : Int) * (111641425760406474689666228496154760590039813570803624736096823261412122397 : Int) = (17914754941933394943629524001066680910859478882765827180481473493035175 : Int) * 1131822221453988132198321 * 98638658655232122611091276412027768221289791866157 := rfl
  have hBridge23 : ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH3) = N3.frac (17914754941933394943629524001066680910859478882765827180481473493035175) (111641425760406474689666228496154760590039813570803624736096823261412122397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111641425760406474689666228496154760590039813570803624736096823261412122397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558207128802032373448331142480773802950199067854018123680484116307060611985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111641425760406474689666228496154760590039813570803624736096823261412122397 + (17914754941933394943629524001066680910859478882765827180481473493035175 : Int) * 5) * (558207128802032373448331142480773802950199067854018123680484116307060611985 : Int) = (111730999535116141664384376116160093994594110965217453871999230628877298272 : Int) * 5 * 111641425760406474689666228496154760590039813570803624736096823261412122397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH3)) = N3.frac (111730999535116141664384376116160093994594110965217453871999230628877298272) (558207128802032373448331142480773802950199067854018123680484116307060611985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558207128802032373448331142480773802950199067854018123680484116307060611985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558207128802032373448331142480773802950199067854018123680484116307060611985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111730999535116141664384376116160093994594110965217453871999230628877298272 : Int) * 558207128802032373448331142480773802950199067854018123680484116307060611985 = (111730999535116141664384376116160093994594110965217453871999230628877298272 : Int) * 558207128802032373448331142480773802950199067854018123680484116307060611985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH3)) = q11EdgeS003G022082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F01LogY ^ 2) 2 3 q11EdgeS003G022082F01LogH3 q11EdgeS003G022082F01LogH2 q11EdgeS003G022082F01LogH3_exact hBridge32
theorem q11EdgeS003G022082F01LogH1_exact : hsum (q11EdgeS003G022082F01LogY ^ 2) 1 5 = q11EdgeS003G022082F01LogH1 := by
  have hBridge1 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt2 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge6 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge8 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F01LogH1 = N3.frac (210739001622304211803686094641451105137123693723673051840963137740318359510419198279751528433775563) (631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F01LogH2 = N3.frac (111730999535116141664384376116160093994594110965217453871999230628877298272) (558207128802032373448331142480773802950199067854018123680484116307060611985) := rfl
  have hInt19 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558207128802032373448331142480773802950199067854018123680484116307060611985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1270230334509975246769 : Int) * (111730999535116141664384376116160093994594110965217453871999230628877298272 : Int) * (631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185 : Int) = (141924104914624465414810160604781243580531525509384595505940115783580522808400026091685217283168 : Int) * 1131822221453988132198321 * 558207128802032373448331142480773802950199067854018123680484116307060611985 := rfl
  have hBridge23 : ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH2) = N3.frac (141924104914624465414810160604781243580531525509384595505940115783580522808400026091685217283168) (631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185 + (141924104914624465414810160604781243580531525509384595505940115783580522808400026091685217283168 : Int) * 3) * (631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185 : Int) = (210739001622304211803686094641451105137123693723673051840963137740318359510419198279751528433775563 : Int) * 3 * 631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH2)) = N3.frac (210739001622304211803686094641451105137123693723673051840963137740318359510419198279751528433775563) (631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210739001622304211803686094641451105137123693723673051840963137740318359510419198279751528433775563 : Int) * 631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185 = (210739001622304211803686094641451105137123693723673051840963137740318359510419198279751528433775563 : Int) * 631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH2)) = q11EdgeS003G022082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F01LogY ^ 2) 1 4 q11EdgeS003G022082F01LogH2 q11EdgeS003G022082F01LogH1 q11EdgeS003G022082F01LogH2_exact hBridge32
theorem q11EdgeS003G022082F01LogH0_exact : hsum (q11EdgeS003G022082F01LogY ^ 2) 0 6 = q11EdgeS003G022082F01LogH0 := by
  have hBridge1 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt2 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge6 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge8 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F01LogH0 = N3.frac (715343043394873865891226398563916052416487689175730671899237437369964021899395454451404381718904982189004415949197671712332) (715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F01LogH1 = N3.frac (210739001622304211803686094641451105137123693723673051840963137740318359510419198279751528433775563) (631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185) := rfl
  have hInt19 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1270230334509975246769 : Int) * (210739001622304211803686094641451105137123693723673051840963137740318359510419198279751528433775563 : Int) * (715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385 : Int) = (267687072524997695165190212176538906221585661196487343636352862443243100979003247142848298068796656279547654815286905947 : Int) * 1131822221453988132198321 * 631791232552168762014813853442538971680629486594491001736371592873604336962832394760979529649477185 := rfl
  have hBridge23 : ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH1) = N3.frac (267687072524997695165190212176538906221585661196487343636352862443243100979003247142848298068796656279547654815286905947) (715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385 + (267687072524997695165190212176538906221585661196487343636352862443243100979003247142848298068796656279547654815286905947 : Int) * 1) * (715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385 : Int) = (715343043394873865891226398563916052416487689175730671899237437369964021899395454451404381718904982189004415949197671712332 : Int) * 1 * 715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH1)) = N3.frac (715343043394873865891226398563916052416487689175730671899237437369964021899395454451404381718904982189004415949197671712332) (715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (715343043394873865891226398563916052416487689175730671899237437369964021899395454451404381718904982189004415949197671712332 : Int) * 715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385 = (715343043394873865891226398563916052416487689175730671899237437369964021899395454451404381718904982189004415949197671712332 : Int) * 715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082F01LogY ^ 2) * q11EdgeS003G022082F01LogH1)) = q11EdgeS003G022082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F01LogY ^ 2) 0 5 q11EdgeS003G022082F01LogH1 q11EdgeS003G022082F01LogH0 q11EdgeS003G022082F01LogH1_exact hBridge32
theorem q11EdgeS003G022082F01LogP0_exact : (q11EdgeS003G022082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082F01LogP0 := by
  have hBridge1 : q11EdgeS003G022082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082F01LogP1_exact : (q11EdgeS003G022082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082F01LogP1 := by
  have hBridge1 : q11EdgeS003G022082F01LogP1 = N3.frac (1270230334509975246769) (1131822221453988132198321) := rfl
  have hBridge2 : q11EdgeS003G022082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt4 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge8 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge10 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1270230334509975246769 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1 * 1131822221453988132198321 := rfl
  have hBridge15 : (q11EdgeS003G022082F01LogP0 * (q11EdgeS003G022082F01LogY ^ 2)) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1270230334509975246769 : Int) * 1131822221453988132198321 = (1270230334509975246769 : Int) * 1131822221453988132198321 := rfl
  have hBridge19 : (q11EdgeS003G022082F01LogP0 * (q11EdgeS003G022082F01LogY ^ 2)) = q11EdgeS003G022082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F01LogY ^ 2) 0 q11EdgeS003G022082F01LogP0 q11EdgeS003G022082F01LogP1 q11EdgeS003G022082F01LogP0_exact hBridge19
theorem q11EdgeS003G022082F01LogP2_exact : (q11EdgeS003G022082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082F01LogP2 := by
  have hBridge1 : q11EdgeS003G022082F01LogP2 = N3.frac (1613485102709323612330313334009102444939361) (1281021540977040553390795797558802184692075219041) := rfl
  have hBridge2 : q11EdgeS003G022082F01LogP1 = N3.frac (1270230334509975246769) (1131822221453988132198321) := rfl
  have hBridge3 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt4 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge8 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge10 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge9.trans hBridge8
  have hInt11 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1281021540977040553390795797558802184692075219041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1270230334509975246769 : Int) * (1270230334509975246769 : Int) * (1281021540977040553390795797558802184692075219041 : Int) = (1613485102709323612330313334009102444939361 : Int) * 1131822221453988132198321 * 1131822221453988132198321 := rfl
  have hBridge15 : (q11EdgeS003G022082F01LogP1 * (q11EdgeS003G022082F01LogY ^ 2)) = N3.frac (1613485102709323612330313334009102444939361) (1281021540977040553390795797558802184692075219041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1281021540977040553390795797558802184692075219041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1281021540977040553390795797558802184692075219041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613485102709323612330313334009102444939361 : Int) * 1281021540977040553390795797558802184692075219041 = (1613485102709323612330313334009102444939361 : Int) * 1281021540977040553390795797558802184692075219041 := rfl
  have hBridge19 : (q11EdgeS003G022082F01LogP1 * (q11EdgeS003G022082F01LogY ^ 2)) = q11EdgeS003G022082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F01LogY ^ 2) 1 q11EdgeS003G022082F01LogP1 q11EdgeS003G022082F01LogP2 q11EdgeS003G022082F01LogP1_exact hBridge19
theorem q11EdgeS003G022082F01LogP3_exact : (q11EdgeS003G022082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082F01LogP3 := by
  have hBridge1 : q11EdgeS003G022082F01LogP3 = N3.frac (2049497721741325900416713044258265791325924272226725861216174609) (1449888646239045125839821149300711176494023552867579542027231470927430161) := rfl
  have hBridge2 : q11EdgeS003G022082F01LogP2 = N3.frac (1613485102709323612330313334009102444939361) (1281021540977040553390795797558802184692075219041) := rfl
  have hBridge3 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt4 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge8 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge10 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge9.trans hBridge8
  have hInt11 : (1281021540977040553390795797558802184692075219041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1449888646239045125839821149300711176494023552867579542027231470927430161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1613485102709323612330313334009102444939361 : Int) * (1270230334509975246769 : Int) * (1449888646239045125839821149300711176494023552867579542027231470927430161 : Int) = (2049497721741325900416713044258265791325924272226725861216174609 : Int) * 1281021540977040553390795797558802184692075219041 * 1131822221453988132198321 := rfl
  have hBridge15 : (q11EdgeS003G022082F01LogP2 * (q11EdgeS003G022082F01LogY ^ 2)) = N3.frac (2049497721741325900416713044258265791325924272226725861216174609) (1449888646239045125839821149300711176494023552867579542027231470927430161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1449888646239045125839821149300711176494023552867579542027231470927430161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1449888646239045125839821149300711176494023552867579542027231470927430161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2049497721741325900416713044258265791325924272226725861216174609 : Int) * 1449888646239045125839821149300711176494023552867579542027231470927430161 = (2049497721741325900416713044258265791325924272226725861216174609 : Int) * 1449888646239045125839821149300711176494023552867579542027231470927430161 := rfl
  have hBridge19 : (q11EdgeS003G022082F01LogP2 * (q11EdgeS003G022082F01LogY ^ 2)) = q11EdgeS003G022082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F01LogY ^ 2) 2 q11EdgeS003G022082F01LogP2 q11EdgeS003G022082F01LogP3 q11EdgeS003G022082F01LogP2_exact hBridge19
theorem q11EdgeS003G022082F01LogP4_exact : (q11EdgeS003G022082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082F01LogP4 := by
  have hBridge1 : q11EdgeS003G022082F01LogP4 = N3.frac (2603334176664916566486708121840598093054173406668690204854890373983022098678967088321) (1641016188447191589648867151798802523845790874271405199315250890580790485617746479898648128959681) := rfl
  have hBridge2 : q11EdgeS003G022082F01LogP3 = N3.frac (2049497721741325900416713044258265791325924272226725861216174609) (1449888646239045125839821149300711176494023552867579542027231470927430161) := rfl
  have hBridge3 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt4 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge8 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge10 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge9.trans hBridge8
  have hInt11 : (1449888646239045125839821149300711176494023552867579542027231470927430161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1641016188447191589648867151798802523845790874271405199315250890580790485617746479898648128959681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2049497721741325900416713044258265791325924272226725861216174609 : Int) * (1270230334509975246769 : Int) * (1641016188447191589648867151798802523845790874271405199315250890580790485617746479898648128959681 : Int) = (2603334176664916566486708121840598093054173406668690204854890373983022098678967088321 : Int) * 1449888646239045125839821149300711176494023552867579542027231470927430161 * 1131822221453988132198321 := rfl
  have hBridge15 : (q11EdgeS003G022082F01LogP3 * (q11EdgeS003G022082F01LogY ^ 2)) = N3.frac (2603334176664916566486708121840598093054173406668690204854890373983022098678967088321) (1641016188447191589648867151798802523845790874271405199315250890580790485617746479898648128959681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1641016188447191589648867151798802523845790874271405199315250890580790485617746479898648128959681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1641016188447191589648867151798802523845790874271405199315250890580790485617746479898648128959681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2603334176664916566486708121840598093054173406668690204854890373983022098678967088321 : Int) * 1641016188447191589648867151798802523845790874271405199315250890580790485617746479898648128959681 = (2603334176664916566486708121840598093054173406668690204854890373983022098678967088321 : Int) * 1641016188447191589648867151798802523845790874271405199315250890580790485617746479898648128959681 := rfl
  have hBridge19 : (q11EdgeS003G022082F01LogP3 * (q11EdgeS003G022082F01LogY ^ 2)) = q11EdgeS003G022082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F01LogY ^ 2) 3 q11EdgeS003G022082F01LogP3 q11EdgeS003G022082F01LogP4 q11EdgeS003G022082F01LogP3_exact hBridge19
theorem q11EdgeS003G022082F01LogP5_exact : (q11EdgeS003G022082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082F01LogP5 := by
  have hBridge1 : q11EdgeS003G022082F01LogP5 = N3.frac (3306834042066327965497406731584950780294101297434541094206538498724724951042799715563177838990531392884849) (1857338587850256800509249891822700035091600268868919959884678141577976048827055717413666320573600481903181476089304895601) := rfl
  have hBridge2 : q11EdgeS003G022082F01LogP4 = N3.frac (2603334176664916566486708121840598093054173406668690204854890373983022098678967088321) (1641016188447191589648867151798802523845790874271405199315250890580790485617746479898648128959681) := rfl
  have hBridge3 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt4 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge8 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge10 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge9.trans hBridge8
  have hInt11 : (1641016188447191589648867151798802523845790874271405199315250890580790485617746479898648128959681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1857338587850256800509249891822700035091600268868919959884678141577976048827055717413666320573600481903181476089304895601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2603334176664916566486708121840598093054173406668690204854890373983022098678967088321 : Int) * (1270230334509975246769 : Int) * (1857338587850256800509249891822700035091600268868919959884678141577976048827055717413666320573600481903181476089304895601 : Int) = (3306834042066327965497406731584950780294101297434541094206538498724724951042799715563177838990531392884849 : Int) * 1641016188447191589648867151798802523845790874271405199315250890580790485617746479898648128959681 * 1131822221453988132198321 := rfl
  have hBridge15 : (q11EdgeS003G022082F01LogP4 * (q11EdgeS003G022082F01LogY ^ 2)) = N3.frac (3306834042066327965497406731584950780294101297434541094206538498724724951042799715563177838990531392884849) (1857338587850256800509249891822700035091600268868919959884678141577976048827055717413666320573600481903181476089304895601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1857338587850256800509249891822700035091600268868919959884678141577976048827055717413666320573600481903181476089304895601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1857338587850256800509249891822700035091600268868919959884678141577976048827055717413666320573600481903181476089304895601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3306834042066327965497406731584950780294101297434541094206538498724724951042799715563177838990531392884849 : Int) * 1857338587850256800509249891822700035091600268868919959884678141577976048827055717413666320573600481903181476089304895601 = (3306834042066327965497406731584950780294101297434541094206538498724724951042799715563177838990531392884849 : Int) * 1857338587850256800509249891822700035091600268868919959884678141577976048827055717413666320573600481903181476089304895601 := rfl
  have hBridge19 : (q11EdgeS003G022082F01LogP4 * (q11EdgeS003G022082F01LogY ^ 2)) = q11EdgeS003G022082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F01LogY ^ 2) 4 q11EdgeS003G022082F01LogP4 q11EdgeS003G022082F01LogP5 q11EdgeS003G022082F01LogP4_exact hBridge19
theorem q11EdgeS003G022082F01LogP6_exact : (q11EdgeS003G022082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082F01LogP6 := by
  have hBridge1 : q11EdgeS003G022082F01LogP6 = N3.frac (4200440911422885328394216759665226094796133929937313888784960023361216695761669529704623613347315542270635365750458159576302881) (2102177086492890943730738370271319877977737566679157895481807300438850336548748779437505794892491252476046934889457645643603998072860043532485921) := rfl
  have hBridge2 : q11EdgeS003G022082F01LogP5 = N3.frac (3306834042066327965497406731584950780294101297434541094206538498724724951042799715563177838990531392884849) (1857338587850256800509249891822700035091600268868919959884678141577976048827055717413666320573600481903181476089304895601) := rfl
  have hBridge3 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hInt4 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge8 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge10 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge9.trans hBridge8
  have hInt11 : (1857338587850256800509249891822700035091600268868919959884678141577976048827055717413666320573600481903181476089304895601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2102177086492890943730738370271319877977737566679157895481807300438850336548748779437505794892491252476046934889457645643603998072860043532485921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3306834042066327965497406731584950780294101297434541094206538498724724951042799715563177838990531392884849 : Int) * (1270230334509975246769 : Int) * (2102177086492890943730738370271319877977737566679157895481807300438850336548748779437505794892491252476046934889457645643603998072860043532485921 : Int) = (4200440911422885328394216759665226094796133929937313888784960023361216695761669529704623613347315542270635365750458159576302881 : Int) * 1857338587850256800509249891822700035091600268868919959884678141577976048827055717413666320573600481903181476089304895601 * 1131822221453988132198321 := rfl
  have hBridge15 : (q11EdgeS003G022082F01LogP5 * (q11EdgeS003G022082F01LogY ^ 2)) = N3.frac (4200440911422885328394216759665226094796133929937313888784960023361216695761669529704623613347315542270635365750458159576302881) (2102177086492890943730738370271319877977737566679157895481807300438850336548748779437505794892491252476046934889457645643603998072860043532485921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2102177086492890943730738370271319877977737566679157895481807300438850336548748779437505794892491252476046934889457645643603998072860043532485921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2102177086492890943730738370271319877977737566679157895481807300438850336548748779437505794892491252476046934889457645643603998072860043532485921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4200440911422885328394216759665226094796133929937313888784960023361216695761669529704623613347315542270635365750458159576302881 : Int) * 2102177086492890943730738370271319877977737566679157895481807300438850336548748779437505794892491252476046934889457645643603998072860043532485921 = (4200440911422885328394216759665226094796133929937313888784960023361216695761669529704623613347315542270635365750458159576302881 : Int) * 2102177086492890943730738370271319877977737566679157895481807300438850336548748779437505794892491252476046934889457645643603998072860043532485921 := rfl
  have hBridge19 : (q11EdgeS003G022082F01LogP5 * (q11EdgeS003G022082F01LogY ^ 2)) = q11EdgeS003G022082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F01LogY ^ 2) 5 q11EdgeS003G022082F01LogP5 q11EdgeS003G022082F01LogP6 q11EdgeS003G022082F01LogP5_exact hBridge19
def q11EdgeS003G022082F01LogPositive : QI := ⟨((2974797439937 : Rat) / 1099511627776), ((2974797439939 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082F01LogPositive_exact : logPos q11EdgeS003G022082F01LogArgument q11EdgeS003G022082F01LogK = q11EdgeS003G022082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082F01LogArgument q11EdgeS003G022082F01LogK q11EdgeS003G022082F01LogDown q11EdgeS003G022082F01LogUp q11EdgeS003G022082F01LogY q11EdgeS003G022082F01LogH0 q11EdgeS003G022082F01LogP6 q11EdgeS003G022082F01LogPositive
    q11EdgeS003G022082F01LogDown_exact q11EdgeS003G022082F01LogUp_exact q11EdgeS003G022082F01LogY_exact q11EdgeS003G022082F01LogH0_exact q11EdgeS003G022082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F01LogDown = N3.frac (514115523001) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G022082F01LogUp = N3.frac (1028231046003) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082F01LogY = N3.frac (-35640290887) (1063871336889) := rfl
  have hBridge7 : q11EdgeS003G022082F01LogH0 = N3.frac (715343043394873865891226398563916052416487689175730671899237437369964021899395454451404381718904982189004415949197671712332) (715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385) := rfl
  have hBridge8 : q11EdgeS003G022082F01LogP6 = N3.frac (4200440911422885328394216759665226094796133929937313888784960023361216695761669529704623613347315542270635365750458159576302881) (2102177086492890943730738370271319877977737566679157895481807300438850336548748779437505794892491252476046934889457645643603998072860043532485921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (514115523001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514115523000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1063871336889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1063871336888 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-35640290887 : Int) * 1 < (0 : Int) * 1063871336889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35640290886 rfl
  have hBridge16 : q11EdgeS003G022082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G022082F01LogY) = N3.frac (35640290887) (1063871336889) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-35640290887) (1063871336889))
  have hInt18 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-35640290887 : Int) * (715343043394873865891226398563916052416487689175730671899237437369964021899395454451404381718904982189004415949197671712332 : Int) * (760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265 : Int) = (-25495034150585168585037536345991367169972360517077482407256779021345961977218892246093611170128158632329671397356947234090643865118484 : Int) * 1063871336889 * 715075356322348868196061208351739513510266103514534184555601084507520778798416451204261533420836185532724868294382384806385 := rfl
  have hBridge22 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogH0) = N3.frac (-25495034150585168585037536345991367169972360517077482407256779021345961977218892246093611170128158632329671397356947234090643865118484) (760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-25495034150585168585037536345991367169972360517077482407256779021345961977218892246093611170128158632329671397356947234090643865118484 : Int) * (760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265 : Int) = (-50990068301170337170075072691982734339944721034154964814513558042691923954437784492187222340256317264659342794713894468181287730236968 : Int) * 1 * 760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogH0)) = N3.frac (-50990068301170337170075072691982734339944721034154964814513558042691923954437784492187222340256317264659342794713894468181287730236968) (760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2102177086492890943730738370271319877977737566679157895481807300438850336548748779437505794892491252476046934889457645643603998072860043532485921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2236445947384614872701301503223638172238736014842553490398950065495759783938304942300386283439959296799430084070758042903003412261878994140696534875840439769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35640290887 : Int) * (4200440911422885328394216759665226094796133929937313888784960023361216695761669529704623613347315542270635365750458159576302881 : Int) * (2236445947384614872701301503223638172238736014842553490398950065495759783938304942300386283439959296799430084070758042903003412261878994140696534875840439769 : Int) = (149704935936767034172814405922999226757157250225976344671721142223260078511186882063437272768547341687101588913655965860822099350856145447 : Int) * 1063871336889 * 2102177086492890943730738370271319877977737566679157895481807300438850336548748779437505794892491252476046934889457645643603998072860043532485921 := rfl
  have hBridge32 : ((-q11EdgeS003G022082F01LogY) * q11EdgeS003G022082F01LogP6) = N3.frac (149704935936767034172814405922999226757157250225976344671721142223260078511186882063437272768547341687101588913655965860822099350856145447) (2236445947384614872701301503223638172238736014842553490398950065495759783938304942300386283439959296799430084070758042903003412261878994140696534875840439769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1063871336889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-35640290887 : Int) * (-35640290887 : Int) * (1131822221453988132198321 : Int) = (1270230334509975246769 : Int) * 1063871336889 * 1063871336889 := rfl
  have hBridge37 : (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) = N3.frac (1270230334509975246769) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G022082F01LogY ^ 2) = (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogY) := pow_two q11EdgeS003G022082F01LogY
  have hBridge39 : (q11EdgeS003G022082F01LogY ^ 2) = N3.frac (1270230334509975246769) (1131822221453988132198321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1131822221453988132198321 - (1270230334509975246769 : Int) * 1) * (1131822221453988132198321 : Int) = (1130551991119478156951552 : Int) * 1 * 1131822221453988132198321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G022082F01LogY ^ 2)) = N3.frac (1130551991119478156951552) (1131822221453988132198321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2236445947384614872701301503223638172238736014842553490398950065495759783938304942300386283439959296799430084070758042903003412261878994140696534875840439769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1131822221453988132198321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2233936011256827577177330252247928830638720776345960798418384085525570632790554137008069773211418205026546880302104396419333591622941294132807958182942998528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1130551991119478156951552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (149704935936767034172814405922999226757157250225976344671721142223260078511186882063437272768547341687101588913655965860822099350856145447 : Int) * 1131822221453988132198321 * (2233936011256827577177330252247928830638720776345960798418384085525570632790554137008069773211418205026546880302104396419333591622941294132807958182942998528 : Int) = (149704935936767034172814405922999226757157250225976344671721142223260078511186882063437272768547341687101588913655965860822099350856145447 : Int) * 2236445947384614872701301503223638172238736014842553490398950065495759783938304942300386283439959296799430084070758042903003412261878994140696534875840439769 * (1130551991119478156951552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G022082F01LogY) * q11EdgeS003G022082F01LogP6) / ((1 : Rat) - (q11EdgeS003G022082F01LogY ^ 2))) = N3.frac (149704935936767034172814405922999226757157250225976344671721142223260078511186882063437272768547341687101588913655965860822099350856145447) (2233936011256827577177330252247928830638720776345960798418384085525570632790554137008069773211418205026546880302104396419333591622941294132807958182942998528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2233936011256827577177330252247928830638720776345960798418384085525570632790554137008069773211418205026546880302104396419333591622941294132807958182942998528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1116968005628413788588665126123964415319360388172980399209192042762785316395277068504034886605709102513273440151052198209666795811470647066403979091471499264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (149704935936767034172814405922999226757157250225976344671721142223260078511186882063437272768547341687101588913655965860822099350856145447 : Int) * (1116968005628413788588665126123964415319360388172980399209192042762785316395277068504034886605709102513273440151052198209666795811470647066403979091471499264 : Int) = (149704935936767034172814405922999226757157250225976344671721142223260078511186882063437272768547341687101588913655965860822099350856145447 : Int) * 1 * 2233936011256827577177330252247928830638720776345960798418384085525570632790554137008069773211418205026546880302104396419333591622941294132807958182942998528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G022082F01LogY) * q11EdgeS003G022082F01LogP6) / ((1 : Rat) - (q11EdgeS003G022082F01LogY ^ 2)))) = N3.frac (149704935936767034172814405922999226757157250225976344671721142223260078511186882063437272768547341687101588913655965860822099350856145447) (1116968005628413788588665126123964415319360388172980399209192042762785316395277068504034886605709102513273440151052198209666795811470647066403979091471499264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G022082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G022082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G022082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G022082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1028231046003 : Int) * 549755813888 - (514115523001 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G022082F01LogUp - q11EdgeS003G022082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1028231046002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (514115523001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1028231046002 : Int) = (1 : Int) * 1099511627776 * (514115523001 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G022082F01LogUp - q11EdgeS003G022082F01LogDown) / q11EdgeS003G022082F01LogDown) = N3.frac (1) (1028231046002) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1116968005628413788588665126123964415319360388172980399209192042762785316395277068504034886605709102513273440151052198209666795811470647066403979091471499264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (430032682166939308606636073557726299897953749446597453695538936463672346812181671374053431343198004467610274458155096310721716387416199120565531950216527216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-50990068301170337170075072691982734339944721034154964814513558042691923954437784492187222340256317264659342794713894468181287730236968 : Int) * 1116968005628413788588665126123964415319360388172980399209192042762785316395277068504034886605709102513273440151052198209666795811470647066403979091471499264 - (149704935936767034172814405922999226757157250225976344671721142223260078511186882063437272768547341687101588913655965860822099350856145447 : Int) * 760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265) * (430032682166939308606636073557726299897953749446597453695538936463672346812181671374053431343198004467610274458155096310721716387416199120565531950216527216640 : Int) = (-28823461622603155908250032860897745550189498204394453157166329409718195027327657793994744372847733281910279555772396108269947034755432713868641791056343684263 : Int) * 760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265 * 1116968005628413788588665126123964415319360388172980399209192042762785316395277068504034886605709102513273440151052198209666795811470647066403979091471499264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082F01LogY) * q11EdgeS003G022082F01LogP6) / ((1 : Rat) - (q11EdgeS003G022082F01LogY ^ 2))))) = N3.frac (-28823461622603155908250032860897745550189498204394453157166329409718195027327657793994744372847733281910279555772396108269947034755432713868641791056343684263) (430032682166939308606636073557726299897953749446597453695538936463672346812181671374053431343198004467610274458155096310721716387416199120565531950216527216640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G022082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (430032682166939308606636073557726299897953749446597453695538936463672346812181671374053431343198004467610274458155096310721716387416199120565531950216527216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (41011112419790202007926566463253622045321822113666291589311498304717287713258902680783599027938652464638736196342000609466716421834583198601296610852864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28823461622603155908250032860897745550189498204394453157166329409718195027327657793994744372847733281910279555772396108269947034755432713868641791056343684263 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 430032682166939308606636073557726299897953749446597453695538936463672346812181671374053431343198004467610274458155096310721716387416199120565531950216527216640) * (41011112419790202007926566463253622045321822113666291589311498304717287713258902680783599027938652464638736196342000609466716421834583198601296610852864000000000000000000000 : Int) = (110958128275678354373995309701228715113200599539030159032433362489683910663885466281115255193332647635204874313608595836401985985828771356736908374958629754802973879878496777 : Int) * 430032682166939308606636073557726299897953749446597453695538936463672346812181671374053431343198004467610274458155096310721716387416199120565531950216527216640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082F01LogY) * q11EdgeS003G022082F01LogP6) / ((1 : Rat) - (q11EdgeS003G022082F01LogY ^ 2))))) + ((q11EdgeS003G022082F01LogK : Rat) * L2.lo)) = N3.frac (110958128275678354373995309701228715113200599539030159032433362489683910663885466281115255193332647635204874313608595836401985985828771356736908374958629754802973879878496777) (41011112419790202007926566463253622045321822113666291589311498304717287713258902680783599027938652464638736196342000609466716421834583198601296610852864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1116968005628413788588665126123964415319360388172980399209192042762785316395277068504034886605709102513273440151052198209666795811470647066403979091471499264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (143344227388979769535545357852575433299317916482199151231846312154557448937393890458017810447732668155870091486051698770240572129138733040188510650072175738880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-50990068301170337170075072691982734339944721034154964814513558042691923954437784492187222340256317264659342794713894468181287730236968 : Int) * 1116968005628413788588665126123964415319360388172980399209192042762785316395277068504034886605709102513273440151052198209666795811470647066403979091471499264 + (149704935936767034172814405922999226757157250225976344671721142223260078511186882063437272768547341687101588913655965860822099350856145447 : Int) * 760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265) * (143344227388979769535545357852575433299317916482199151231846312154557448937393890458017810447732668155870091486051698770240572129138733040188510650072175738880 : Int) = (-9607820540867718597659077396529043079040801881228349518051748911905469876700792760694827973077944697687859841330314336400574523746779667011875096965703896691 : Int) * 760748175307035328836399691493237888386853276772148344365258782127994397115217756978848751574422146150967246291361036932540851373236265 * 1116968005628413788588665126123964415319360388172980399209192042762785316395277068504034886605709102513273440151052198209666795811470647066403979091471499264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F01LogY) * q11EdgeS003G022082F01LogP6) / ((1 : Rat) - (q11EdgeS003G022082F01LogY ^ 2))))) = N3.frac (-9607820540867718597659077396529043079040801881228349518051748911905469876700792760694827973077944697687859841330314336400574523746779667011875096965703896691) (143344227388979769535545357852575433299317916482199151231846312154557448937393890458017810447732668155870091486051698770240572129138733040188510650072175738880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (143344227388979769535545357852575433299317916482199151231846312154557448937393890458017810447732668155870091486051698770240572129138733040188510650072175738880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1028231046002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (143344227388979769535545357852575433299317916482199151231846312154557448937393890458017810447732668155870091486051698770240572129138733040188510650072175738880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9607820540867718597659077396529043079040801881228349518051748911905469876700792760694827973077944697687859841330314336400574523746779667011875096965703896691 : Int) * 1028231046002 + (1 : Int) * 143344227388979769535545357852575433299317916482199151231846312154557448937393890458017810447732668155870091486051698770240572129138733040188510650072175738880) * (143344227388979769535545357852575433299317916482199151231846312154557448937393890458017810447732668155870091486051698770240572129138733040188510650072175738880 : Int) = (-9607820540728310020232500692696768202908622846102178509194711532376538363193954351236434500645192435213510118543475441399462078266079459445707781857173147251 : Int) * 143344227388979769535545357852575433299317916482199151231846312154557448937393890458017810447732668155870091486051698770240572129138733040188510650072175738880 * 1028231046002 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F01LogY) * q11EdgeS003G022082F01LogP6) / ((1 : Rat) - (q11EdgeS003G022082F01LogY ^ 2))))) + ((q11EdgeS003G022082F01LogUp - q11EdgeS003G022082F01LogDown) / q11EdgeS003G022082F01LogDown)) = N3.frac (-9607820540728310020232500692696768202908622846102178509194711532376538363193954351236434500645192435213510118543475441399462078266079459445707781857173147251) (143344227388979769535545357852575433299317916482199151231846312154557448937393890458017810447732668155870091486051698770240572129138733040188510650072175738880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G022082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (143344227388979769535545357852575433299317916482199151231846312154557448937393890458017810447732668155870091486051698770240572129138733040188510650072175738880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13670370806596734002642188821084540681773940704555430529770499434905762571086300893594533009312884154879578732114000203155572140611527732867098870284288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9607820540728310020232500692696768202908622846102178509194711532376538363193954351236434500645192435213510118543475441399462078266079459445707781857173147251 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 143344227388979769535545357852575433299317916482199151231846312154557448937393890458017810447732668155870091486051698770240572129138733040188510650072175738880) * (13670370806596734002642188821084540681773940704555430529770499434905762571086300893594533009312884154879578732114000203155572140611527732867098870284288000000000000000000000 : Int) = (36986042758572746499695387527600326854746643466399501266641695177402589570219409224128952934080779581994750525416667673729339932395735176798248598506949443076931429496625661 : Int) * 143344227388979769535545357852575433299317916482199151231846312154557448937393890458017810447732668155870091486051698770240572129138733040188510650072175738880 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F01LogY) * q11EdgeS003G022082F01LogP6) / ((1 : Rat) - (q11EdgeS003G022082F01LogY ^ 2))))) + ((q11EdgeS003G022082F01LogUp - q11EdgeS003G022082F01LogDown) / q11EdgeS003G022082F01LogDown)) + ((q11EdgeS003G022082F01LogK : Rat) * L2.hi)) = N3.frac (36986042758572746499695387527600326854746643466399501266641695177402589570219409224128952934080779581994750525416667673729339932395735176798248598506949443076931429496625661) (13670370806596734002642188821084540681773940704555430529770499434905762571086300893594533009312884154879578732114000203155572140611527732867098870284288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (41011112419790202007926566463253622045321822113666291589311498304717287713258902680783599027938652464638736196342000609466716421834583198601296610852864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2974797439937 : Int) * 41011112419790202007926566463253622045321822113666291589311498304717287713258902680783599027938652464638736196342000609466716421834583198601296610852864000000000000000000000 ≤ (110958128275678354373995309701228715113200599539030159032433362489683910663885466281115255193332647635204874313608595836401985985828771356736908374958629754802973879878496777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8921300544525557809873537422221093363566961090555419970713601817225221508918732877791893531080543363997519477562067874657394769352113994635600977495996830816284379239677952 rfl
  have hInt115 : (110958128275678354373995309701228715113200599539030159032433362489683910663885466281115255193332647635204874313608595836401985985828771356736908374958629754802973879878496777 : Int) * 1099511627776 < ((2974797439937 : Int)+1) * 41011112419790202007926566463253622045321822113666291589311498304717287713258902680783599027938652464638736196342000609466716421834583198601296610852864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32089811875264644198053029041032528681754861023110871618597896487492066204340169802991705496858109100641216718779932734809321652482469203965695633356867169183715620760322047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082F01LogY) * q11EdgeS003G022082F01LogP6) / ((1 : Rat) - (q11EdgeS003G022082F01LogY ^ 2))))) + ((q11EdgeS003G022082F01LogK : Rat) * L2.lo))) = N3.frac (2974797439937) 1099511627776 := root129_rdn_cert (2974797439937 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13670370806596734002642188821084540681773940704555430529770499434905762571086300893594533009312884154879578732114000203155572140611527732867098870284288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2974797439939 : Int)-1) * 13670370806596734002642188821084540681773940704555430529770499434905762571086300893594533009312884154879578732114000203155572140611527732867098870284288000000000000000000000 < (36986042758572746499695387527600326854746643466399501266641695177402589570219409224128952934080779581994750525416667673729339932395735176798248598506949443076931429496625661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3921448979142795835869570402396325459924045223095259824592177278394251563715717585046288099177508319271823468177908487625318137530604379454780740559386040969460825441959935 rfl
  have hInt119 : (36986042758572746499695387527600326854746643466399501266641695177402589570219409224128952934080779581994750525416667673729339932395735176798248598506949443076931429496625661 : Int) * 1099511627776 ≤ (2974797439939 : Int) * 13670370806596734002642188821084540681773940704555430529770499434905762571086300893594533009312884154879578732114000203155572140611527732867098870284288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9748921827453938166772618418688215221849895481460170705178322156511511007370583308548244910135375835607755263936091715530254003080923353412318129724901959030539174558040064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F01LogY) * q11EdgeS003G022082F01LogP6) / ((1 : Rat) - (q11EdgeS003G022082F01LogY ^ 2))))) + ((q11EdgeS003G022082F01LogUp - q11EdgeS003G022082F01LogDown) / q11EdgeS003G022082F01LogDown)) + ((q11EdgeS003G022082F01LogK : Rat) * L2.hi))) = N3.frac (2974797439939) 1099511627776 := root129_rup_cert (2974797439939 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G022082F01LogPositive.lo = N3.frac (2974797439937) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G022082F01LogPositive.hi = N3.frac (2974797439939) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2974797439937 : Int) * 1099511627776 = (2974797439937 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082F01LogY) * q11EdgeS003G022082F01LogP6) / ((1 : Rat) - (q11EdgeS003G022082F01LogY ^ 2))))) + ((q11EdgeS003G022082F01LogK : Rat) * L2.lo))) = q11EdgeS003G022082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2974797439939 : Int) * 1099511627776 = (2974797439939 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G022082F01LogY * q11EdgeS003G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F01LogY) * q11EdgeS003G022082F01LogP6) / ((1 : Rat) - (q11EdgeS003G022082F01LogY ^ 2))))) + ((q11EdgeS003G022082F01LogUp - q11EdgeS003G022082F01LogDown) / q11EdgeS003G022082F01LogDown)) + ((q11EdgeS003G022082F01LogK : Rat) * L2.hi))) = q11EdgeS003G022082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G022082F01LogValue : QI := ⟨((2974797439937 : Rat) / 1099511627776), ((2974797439939 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082F01LogValue_exact : logI q11EdgeS003G022082F01LogArgument = q11EdgeS003G022082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082F01LogArgument q11EdgeS003G022082F01LogK q11EdgeS003G022082F01LogPositive q11EdgeS003G022082F01LogValue q11EdgeS003G022082F01LogK_exact q11EdgeS003G022082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F01LogArgument = N3.frac (389662519223701380119369183121884498782886441) (26042205717066336838811277728069436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt7 : (0 : Int) * 26042205717066336838811277728069436025000000 < (389662519223701380119369183121884498782886441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389662519223701380119369183121884498782886440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082F01LogPositive.lo = N3.frac (2974797439937) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G022082F01LogPositive.hi = N3.frac (2974797439939) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G022082F01LogValue.lo = N3.frac (2974797439937) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G022082F01LogValue.hi = N3.frac (2974797439939) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2974797439937 : Int) * 1099511627776 = (2974797439937 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G022082F01LogPositive.lo = q11EdgeS003G022082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2974797439939 : Int) * 1099511627776 = (2974797439939 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G022082F01LogPositive.hi = q11EdgeS003G022082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082F01AtanMagnitude : Rat := ((19671240571434363873229 : Rat) / 1644631753450000000000)
def q11EdgeS003G022082F01AtanReduced : Rat := ((1644631753450000000000 : Rat) / 19671240571434363873229)
def q11EdgeS003G022082F01AtanRatio : Rat := ((1644631753450000000000 : Rat) / 19671240571434363873229)
def q11EdgeS003G022082F01AtanDown : Rat := ((45962829079 : Rat) / 549755813888)
def q11EdgeS003G022082F01AtanUp : Rat := ((91925658159 : Rat) / 1099511627776)
def q11EdgeS003G022082F01AtanIndex : Nat := 0
theorem q11EdgeS003G022082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082F01AtanArgument = q11EdgeS003G022082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082F01AtanArgument = N3.frac (19671240571434363873229) (1644631753450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (0 : Int) * 1644631753450000000000 ≤ (19671240571434363873229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19671240571434363873229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082F01AtanMagnitude = N3.frac (19671240571434363873229) (1644631753450000000000) := rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19671240571434363873229 : Int) * 1644631753450000000000 = (19671240571434363873229 : Int) * 1644631753450000000000 := rfl
  have hBridge11 : q11EdgeS003G022082F01AtanArgument = q11EdgeS003G022082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082F01AtanMagnitude = q11EdgeS003G022082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G022082F01AtanMagnitude = N3.frac (19671240571434363873229) (1644631753450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (1 : Int) * 1644631753450000000000 < (19671240571434363873229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18026608817984363873228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19671240571434363873229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19671240571434363873229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1644631753450000000000 * (19671240571434363873229 : Int) = (1644631753450000000000 : Int) * 1 * (19671240571434363873229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082F01AtanMagnitude) = N3.frac (1644631753450000000000) (19671240571434363873229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082F01AtanReduced = N3.frac (1644631753450000000000) (19671240571434363873229) := rfl
  have hInt14 : (19671240571434363873229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19671240571434363873229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1644631753450000000000 : Int) * 19671240571434363873229 = (1644631753450000000000 : Int) * 19671240571434363873229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082F01AtanMagnitude) = q11EdgeS003G022082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082F01AtanIndex_exact : atIdx q11EdgeS003G022082F01AtanReduced = q11EdgeS003G022082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G022082F01AtanReduced = N3.frac (1644631753450000000000) (19671240571434363873229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19671240571434363873229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19671240571434363873228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1644631753450000000000 : Int) * 8 < (1 : Int) * 19671240571434363873229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6514186543834363873228 rfl
  have hBridge13 : q11EdgeS003G022082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G022082F01AtanIndex]
theorem q11EdgeS003G022082F01AtanRatio_exact : (q11EdgeS003G022082F01AtanReduced - (q11EdgeS003G022082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082F01AtanReduced * ((q11EdgeS003G022082F01AtanIndex : Rat) / 4)) = q11EdgeS003G022082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G022082F01AtanReduced = N3.frac (1644631753450000000000) (19671240571434363873229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G022082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G022082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G022082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19671240571434363873229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19671240571434363873229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1644631753450000000000 : Int) * 1 - (0 : Int) * 19671240571434363873229) * (19671240571434363873229 : Int) = (1644631753450000000000 : Int) * 19671240571434363873229 * 1 := rfl
  have hBridge16 : (q11EdgeS003G022082F01AtanReduced - ((q11EdgeS003G022082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1644631753450000000000) (19671240571434363873229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19671240571434363873229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1644631753450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19671240571434363873229 * 1 := rfl
  have hBridge22 : (q11EdgeS003G022082F01AtanReduced * ((q11EdgeS003G022082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082F01AtanReduced * ((q11EdgeS003G022082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19671240571434363873229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19671240571434363873229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1644631753450000000000 : Int) * 1 * (19671240571434363873229 : Int) = (1644631753450000000000 : Int) * 19671240571434363873229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082F01AtanReduced - ((q11EdgeS003G022082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082F01AtanReduced * ((q11EdgeS003G022082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1644631753450000000000) (19671240571434363873229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082F01AtanRatio = N3.frac (1644631753450000000000) (19671240571434363873229) := rfl
  have hInt35 : (19671240571434363873229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19671240571434363873229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1644631753450000000000 : Int) * 19671240571434363873229 = (1644631753450000000000 : Int) * 19671240571434363873229 := rfl
  have hBridge38 : ((q11EdgeS003G022082F01AtanReduced - ((q11EdgeS003G022082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082F01AtanReduced * ((q11EdgeS003G022082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082F01AtanDown_exact : rdn q11EdgeS003G022082F01AtanRatio = q11EdgeS003G022082F01AtanDown := by
  have hBridge1 : q11EdgeS003G022082F01AtanRatio = N3.frac (1644631753450000000000) (19671240571434363873229) := rfl
  have hInt2 : 0 < (19671240571434363873229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91925658158 : Int) * 19671240571434363873229 ≤ (1644631753450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14450690682566098347818 rfl
  have hInt4 : (1644631753450000000000 : Int) * 1099511627776 < ((91925658158 : Int)+1) * 19671240571434363873229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5220549888868265525410 rfl
  have hBridge5 : (rdn q11EdgeS003G022082F01AtanRatio) = N3.frac (91925658158) 1099511627776 := root129_rdn_cert (91925658158 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91925658158 : Int) * 549755813888 = (45962829079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082F01AtanRatio) = q11EdgeS003G022082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082F01AtanUp_exact : rup q11EdgeS003G022082F01AtanRatio = q11EdgeS003G022082F01AtanUp := by
  have hBridge1 : q11EdgeS003G022082F01AtanRatio = N3.frac (1644631753450000000000) (19671240571434363873229) := rfl
  have hInt2 : 0 < (19671240571434363873229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91925658159 : Int)-1) * 19671240571434363873229 < (1644631753450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14450690682566098347817 rfl
  have hInt4 : (1644631753450000000000 : Int) * 1099511627776 ≤ (91925658159 : Int) * 19671240571434363873229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5220549888868265525411 rfl
  have hBridge5 : (rup q11EdgeS003G022082F01AtanRatio) = N3.frac (91925658159) 1099511627776 := root129_rup_cert (91925658159 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082F01AtanUp = N3.frac (91925658159) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91925658159 : Int) * 1099511627776 = (91925658159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082F01AtanRatio) = q11EdgeS003G022082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082F01AtanH0 : Rat := ((8717514962763946285306473221385352028817442516203713728357920026395107342972402456171570016118251486647563428880637814357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G022082F01AtanH1 : Rat := ((9596756310858054047825033203256863911781734665051883101319596156258921186138480989067605203685883 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G022082F01AtanH2 : Rat := ((19036636397472752327390710620151496796709909107092419801673241098125748917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G022082F01AtanH3 : Rat := ((8994158925725003240373704144450952603006068905759 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G022082F01AtanH4 : Rat := ((3305532769027721918547815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G022082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082F01AtanP1 : Rat := ((2112581656945367988241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G022082F01AtanP2 : Rat := ((4463001257262036477148841247382835514274081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G022082F01AtanP3 : Rat := ((9428454591015893566922370317062095134283341893341632594459081521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G022082F01AtanP4 : Rat := ((19918380222322518302858923641682660922074050984823839235132718062627514077100388394561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G022082F01AtanP5 : Rat := ((42079204693741952922140375889970148639213856272180468808386628624022167243668466222428160716181876316357201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G022082F01AtanP6 : Rat := ((88895755974848680829033428918481988865697174410226348553880740118670469067554306100093054064292625395999761763964146790923673441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G022082F01AtanH6_exact : hsum (-q11EdgeS003G022082F01AtanDown ^ 2) 6 0 = q11EdgeS003G022082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45962829079 : Int) * (45962829079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01AtanDown ^ 2) = (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) := pow_two q11EdgeS003G022082F01AtanDown
  have hBridge8 : (q11EdgeS003G022082F01AtanDown ^ 2) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F01AtanDown ^ 2)) = N3.frac (-2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082F01AtanH5_exact : hsum (-q11EdgeS003G022082F01AtanDown ^ 2) 5 1 = q11EdgeS003G022082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45962829079 : Int) * (45962829079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01AtanDown ^ 2) = (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) := pow_two q11EdgeS003G022082F01AtanDown
  have hBridge8 : (q11EdgeS003G022082F01AtanDown ^ 2) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F01AtanDown ^ 2)) = N3.frac (-2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2112581656945367988241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH6)) = q11EdgeS003G022082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F01AtanDown ^ 2) 5 0 q11EdgeS003G022082F01AtanH6 q11EdgeS003G022082F01AtanH5 q11EdgeS003G022082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8b972896aece5b6a : q11EdgeS003G022082F01AtanH4 = N3.frac (3305532769027721918547815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanH4_exact : hsum (-q11EdgeS003G022082F01AtanDown ^ 2) 4 2 = q11EdgeS003G022082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45962829079 : Int) * (45962829079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01AtanDown ^ 2) = (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) := pow_two q11EdgeS003G022082F01AtanDown
  have hBridge8 : (q11EdgeS003G022082F01AtanDown ^ 2) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F01AtanDown ^ 2)) = N3.frac (-2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F01AtanH4 = N3.frac (3305532769027721918547815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8b972896aece5b6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2112581656945367988241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2112581656945367988241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH5) = N3.frac (-2112581656945367988241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2112581656945367988241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3305532769027721918547815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH5)) = N3.frac (3305532769027721918547815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3305532769027721918547815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3305532769027721918547815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH5)) = q11EdgeS003G022082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F01AtanDown ^ 2) 4 1 q11EdgeS003G022082F01AtanH5 q11EdgeS003G022082F01AtanH4 q11EdgeS003G022082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1ceceb5dedf9eff7 : q11EdgeS003G022082F01AtanH3 = N3.frac (8994158925725003240373704144450952603006068905759) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanH3_exact : hsum (-q11EdgeS003G022082F01AtanDown ^ 2) 3 3 = q11EdgeS003G022082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45962829079 : Int) * (45962829079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01AtanDown ^ 2) = (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) := pow_two q11EdgeS003G022082F01AtanDown
  have hBridge8 : (q11EdgeS003G022082F01AtanDown ^ 2) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F01AtanDown ^ 2)) = N3.frac (-2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F01AtanH3 = N3.frac (8994158925725003240373704144450952603006068905759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ceceb5dedf9eff7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F01AtanH4 = N3.frac (3305532769027721918547815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8b972896aece5b6a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2112581656945367988241 : Int) * (3305532769027721918547815 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6983207894279795144513679711578368730716243415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH4) = N3.frac (-6983207894279795144513679711578368730716243415) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6983207894279795144513679711578368730716243415 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8994158925725003240373704144450952603006068905759 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH4)) = N3.frac (8994158925725003240373704144450952603006068905759) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8994158925725003240373704144450952603006068905759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8994158925725003240373704144450952603006068905759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH4)) = q11EdgeS003G022082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F01AtanDown ^ 2) 3 2 q11EdgeS003G022082F01AtanH4 q11EdgeS003G022082F01AtanH3 q11EdgeS003G022082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_55a8047bf0f422b5 : q11EdgeS003G022082F01AtanH2 = N3.frac (19036636397472752327390710620151496796709909107092419801673241098125748917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanH2_exact : hsum (-q11EdgeS003G022082F01AtanDown ^ 2) 2 4 = q11EdgeS003G022082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45962829079 : Int) * (45962829079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01AtanDown ^ 2) = (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) := pow_two q11EdgeS003G022082F01AtanDown
  have hBridge8 : (q11EdgeS003G022082F01AtanDown ^ 2) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F01AtanDown ^ 2)) = N3.frac (-2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F01AtanH2 = N3.frac (19036636397472752327390710620151496796709909107092419801673241098125748917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_55a8047bf0f422b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F01AtanH3 = N3.frac (8994158925725003240373704144450952603006068905759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ceceb5dedf9eff7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2112581656945367988241 : Int) * (8994158925725003240373704144450952603006068905759 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-19000895166138098275686526016083551496912992752778345847455210049179919 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH3) = N3.frac (-19000895166138098275686526016083551496912992752778345847455210049179919) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-19000895166138098275686526016083551496912992752778345847455210049179919 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19036636397472752327390710620151496796709909107092419801673241098125748917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH3)) = N3.frac (19036636397472752327390710620151496796709909107092419801673241098125748917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19036636397472752327390710620151496796709909107092419801673241098125748917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19036636397472752327390710620151496796709909107092419801673241098125748917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH3)) = q11EdgeS003G022082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F01AtanDown ^ 2) 2 3 q11EdgeS003G022082F01AtanH3 q11EdgeS003G022082F01AtanH2 q11EdgeS003G022082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64d3080d338ff601 : q11EdgeS003G022082F01AtanH1 = N3.frac (9596756310858054047825033203256863911781734665051883101319596156258921186138480989067605203685883) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanH1_exact : hsum (-q11EdgeS003G022082F01AtanDown ^ 2) 1 5 = q11EdgeS003G022082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45962829079 : Int) * (45962829079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01AtanDown ^ 2) = (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) := pow_two q11EdgeS003G022082F01AtanDown
  have hBridge8 : (q11EdgeS003G022082F01AtanDown ^ 2) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F01AtanDown ^ 2)) = N3.frac (-2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F01AtanH1 = N3.frac (9596756310858054047825033203256863911781734665051883101319596156258921186138480989067605203685883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64d3080d338ff601
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F01AtanH2 = N3.frac (19036636397472752327390710620151496796709909107092419801673241098125748917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_55a8047bf0f422b5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2112581656945367988241 : Int) * (19036636397472752327390710620151496796709909107092419801673241098125748917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-40216448863239487980631135125295042773436129174421388089907972782734217285893367481305774484997 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH2) = N3.frac (-40216448863239487980631135125295042773436129174421388089907972782734217285893367481305774484997) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-40216448863239487980631135125295042773436129174421388089907972782734217285893367481305774484997 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9596756310858054047825033203256863911781734665051883101319596156258921186138480989067605203685883 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH2)) = N3.frac (9596756310858054047825033203256863911781734665051883101319596156258921186138480989067605203685883) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9596756310858054047825033203256863911781734665051883101319596156258921186138480989067605203685883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9596756310858054047825033203256863911781734665051883101319596156258921186138480989067605203685883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH2)) = q11EdgeS003G022082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F01AtanDown ^ 2) 1 4 q11EdgeS003G022082F01AtanH2 q11EdgeS003G022082F01AtanH1 q11EdgeS003G022082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cdbc8f8e808541b1 : q11EdgeS003G022082F01AtanH0 = N3.frac (8717514962763946285306473221385352028817442516203713728357920026395107342972402456171570016118251486647563428880637814357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanH0_exact : hsum (-q11EdgeS003G022082F01AtanDown ^ 2) 0 6 = q11EdgeS003G022082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45962829079 : Int) * (45962829079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F01AtanDown ^ 2) = (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) := pow_two q11EdgeS003G022082F01AtanDown
  have hBridge8 : (q11EdgeS003G022082F01AtanDown ^ 2) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F01AtanDown ^ 2)) = N3.frac (-2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F01AtanH0 = N3.frac (8717514962763946285306473221385352028817442516203713728357920026395107342972402456171570016118251486647563428880637814357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cdbc8f8e808541b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F01AtanH1 = N3.frac (9596756310858054047825033203256863911781734665051883101319596156258921186138480989067605203685883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64d3080d338ff601
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2112581656945367988241 : Int) * (9596756310858054047825033203256863911781734665051883101319596156258921186138480989067605203685883 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-20273931348493424808526711222495768597040464414703724726293518930423917074818969015657668565027405857714394249801701803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH1) = N3.frac (-20273931348493424808526711222495768597040464414703724726293518930423917074818969015657668565027405857714394249801701803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-20273931348493424808526711222495768597040464414703724726293518930423917074818969015657668565027405857714394249801701803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8717514962763946285306473221385352028817442516203713728357920026395107342972402456171570016118251486647563428880637814357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH1)) = N3.frac (8717514962763946285306473221385352028817442516203713728357920026395107342972402456171570016118251486647563428880637814357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8717514962763946285306473221385352028817442516203713728357920026395107342972402456171570016118251486647563428880637814357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8717514962763946285306473221385352028817442516203713728357920026395107342972402456171570016118251486647563428880637814357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082F01AtanDown ^ 2)) * q11EdgeS003G022082F01AtanH1)) = q11EdgeS003G022082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F01AtanDown ^ 2) 0 5 q11EdgeS003G022082F01AtanH1 q11EdgeS003G022082F01AtanH0 q11EdgeS003G022082F01AtanH1_exact hBridge33
theorem q11EdgeS003G022082F01AtanP0_exact : (q11EdgeS003G022082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G022082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_de89e87d1e9384fe : q11EdgeS003G022082F01AtanP1 = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanP1_exact : (q11EdgeS003G022082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G022082F01AtanP1 = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_de89e87d1e9384fe
  have hBridge2 : q11EdgeS003G022082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45962829079 : Int) * (45962829079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F01AtanDown ^ 2) = (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) := pow_two q11EdgeS003G022082F01AtanDown
  have hBridge10 : (q11EdgeS003G022082F01AtanDown ^ 2) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2112581656945367988241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F01AtanP0 * (q11EdgeS003G022082F01AtanDown ^ 2)) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2112581656945367988241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2112581656945367988241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F01AtanP0 * (q11EdgeS003G022082F01AtanDown ^ 2)) = q11EdgeS003G022082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F01AtanDown ^ 2) 0 q11EdgeS003G022082F01AtanP0 q11EdgeS003G022082F01AtanP1 q11EdgeS003G022082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_184e92c9f61de0ac : q11EdgeS003G022082F01AtanP2 = N3.frac (4463001257262036477148841247382835514274081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanP2_exact : (q11EdgeS003G022082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G022082F01AtanP2 = N3.frac (4463001257262036477148841247382835514274081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_184e92c9f61de0ac
  have hBridge2 : q11EdgeS003G022082F01AtanP1 = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_de89e87d1e9384fe
  have hBridge3 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45962829079 : Int) * (45962829079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F01AtanDown ^ 2) = (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) := pow_two q11EdgeS003G022082F01AtanDown
  have hBridge10 : (q11EdgeS003G022082F01AtanDown ^ 2) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2112581656945367988241 : Int) * (2112581656945367988241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4463001257262036477148841247382835514274081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F01AtanP1 * (q11EdgeS003G022082F01AtanDown ^ 2)) = N3.frac (4463001257262036477148841247382835514274081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4463001257262036477148841247382835514274081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4463001257262036477148841247382835514274081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F01AtanP1 * (q11EdgeS003G022082F01AtanDown ^ 2)) = q11EdgeS003G022082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F01AtanDown ^ 2) 1 q11EdgeS003G022082F01AtanP1 q11EdgeS003G022082F01AtanP2 q11EdgeS003G022082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c167d6c0cb5944fc : q11EdgeS003G022082F01AtanP3 = N3.frac (9428454591015893566922370317062095134283341893341632594459081521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanP3_exact : (q11EdgeS003G022082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G022082F01AtanP3 = N3.frac (9428454591015893566922370317062095134283341893341632594459081521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c167d6c0cb5944fc
  have hBridge2 : q11EdgeS003G022082F01AtanP2 = N3.frac (4463001257262036477148841247382835514274081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_184e92c9f61de0ac
  have hBridge3 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45962829079 : Int) * (45962829079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F01AtanDown ^ 2) = (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) := pow_two q11EdgeS003G022082F01AtanDown
  have hBridge10 : (q11EdgeS003G022082F01AtanDown ^ 2) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4463001257262036477148841247382835514274081 : Int) * (2112581656945367988241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9428454591015893566922370317062095134283341893341632594459081521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F01AtanP2 * (q11EdgeS003G022082F01AtanDown ^ 2)) = N3.frac (9428454591015893566922370317062095134283341893341632594459081521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9428454591015893566922370317062095134283341893341632594459081521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9428454591015893566922370317062095134283341893341632594459081521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F01AtanP2 * (q11EdgeS003G022082F01AtanDown ^ 2)) = q11EdgeS003G022082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F01AtanDown ^ 2) 2 q11EdgeS003G022082F01AtanP2 q11EdgeS003G022082F01AtanP3 q11EdgeS003G022082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_62f6c4c29d666d64 : q11EdgeS003G022082F01AtanP4 = N3.frac (19918380222322518302858923641682660922074050984823839235132718062627514077100388394561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanP4_exact : (q11EdgeS003G022082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G022082F01AtanP4 = N3.frac (19918380222322518302858923641682660922074050984823839235132718062627514077100388394561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_62f6c4c29d666d64
  have hBridge2 : q11EdgeS003G022082F01AtanP3 = N3.frac (9428454591015893566922370317062095134283341893341632594459081521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c167d6c0cb5944fc
  have hBridge3 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45962829079 : Int) * (45962829079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F01AtanDown ^ 2) = (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) := pow_two q11EdgeS003G022082F01AtanDown
  have hBridge10 : (q11EdgeS003G022082F01AtanDown ^ 2) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9428454591015893566922370317062095134283341893341632594459081521 : Int) * (2112581656945367988241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (19918380222322518302858923641682660922074050984823839235132718062627514077100388394561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F01AtanP3 * (q11EdgeS003G022082F01AtanDown ^ 2)) = N3.frac (19918380222322518302858923641682660922074050984823839235132718062627514077100388394561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19918380222322518302858923641682660922074050984823839235132718062627514077100388394561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (19918380222322518302858923641682660922074050984823839235132718062627514077100388394561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F01AtanP3 * (q11EdgeS003G022082F01AtanDown ^ 2)) = q11EdgeS003G022082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F01AtanDown ^ 2) 3 q11EdgeS003G022082F01AtanP3 q11EdgeS003G022082F01AtanP4 q11EdgeS003G022082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2954e9bee92c7186 : q11EdgeS003G022082F01AtanP5 = N3.frac (42079204693741952922140375889970148639213856272180468808386628624022167243668466222428160716181876316357201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanP5_exact : (q11EdgeS003G022082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G022082F01AtanP5 = N3.frac (42079204693741952922140375889970148639213856272180468808386628624022167243668466222428160716181876316357201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2954e9bee92c7186
  have hBridge2 : q11EdgeS003G022082F01AtanP4 = N3.frac (19918380222322518302858923641682660922074050984823839235132718062627514077100388394561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_62f6c4c29d666d64
  have hBridge3 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45962829079 : Int) * (45962829079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F01AtanDown ^ 2) = (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) := pow_two q11EdgeS003G022082F01AtanDown
  have hBridge10 : (q11EdgeS003G022082F01AtanDown ^ 2) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19918380222322518302858923641682660922074050984823839235132718062627514077100388394561 : Int) * (2112581656945367988241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (42079204693741952922140375889970148639213856272180468808386628624022167243668466222428160716181876316357201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F01AtanP4 * (q11EdgeS003G022082F01AtanDown ^ 2)) = N3.frac (42079204693741952922140375889970148639213856272180468808386628624022167243668466222428160716181876316357201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42079204693741952922140375889970148639213856272180468808386628624022167243668466222428160716181876316357201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (42079204693741952922140375889970148639213856272180468808386628624022167243668466222428160716181876316357201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F01AtanP4 * (q11EdgeS003G022082F01AtanDown ^ 2)) = q11EdgeS003G022082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F01AtanDown ^ 2) 4 q11EdgeS003G022082F01AtanP4 q11EdgeS003G022082F01AtanP5 q11EdgeS003G022082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9d4e8ecea186fab8 : q11EdgeS003G022082F01AtanP6 = N3.frac (88895755974848680829033428918481988865697174410226348553880740118670469067554306100093054064292625395999761763964146790923673441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanP6_exact : (q11EdgeS003G022082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G022082F01AtanP6 = N3.frac (88895755974848680829033428918481988865697174410226348553880740118670469067554306100093054064292625395999761763964146790923673441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9d4e8ecea186fab8
  have hBridge2 : q11EdgeS003G022082F01AtanP5 = N3.frac (42079204693741952922140375889970148639213856272180468808386628624022167243668466222428160716181876316357201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2954e9bee92c7186
  have hBridge3 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45962829079 : Int) * (45962829079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2112581656945367988241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F01AtanDown ^ 2) = (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanDown) := pow_two q11EdgeS003G022082F01AtanDown
  have hBridge10 : (q11EdgeS003G022082F01AtanDown ^ 2) = N3.frac (2112581656945367988241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42079204693741952922140375889970148639213856272180468808386628624022167243668466222428160716181876316357201 : Int) * (2112581656945367988241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (88895755974848680829033428918481988865697174410226348553880740118670469067554306100093054064292625395999761763964146790923673441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F01AtanP5 * (q11EdgeS003G022082F01AtanDown ^ 2)) = N3.frac (88895755974848680829033428918481988865697174410226348553880740118670469067554306100093054064292625395999761763964146790923673441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88895755974848680829033428918481988865697174410226348553880740118670469067554306100093054064292625395999761763964146790923673441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (88895755974848680829033428918481988865697174410226348553880740118670469067554306100093054064292625395999761763964146790923673441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F01AtanP5 * (q11EdgeS003G022082F01AtanDown ^ 2)) = q11EdgeS003G022082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F01AtanDown ^ 2) 5 q11EdgeS003G022082F01AtanP5 q11EdgeS003G022082F01AtanP6 q11EdgeS003G022082F01AtanP5_exact hBridge19
def q11EdgeS003G022082F01AtanSeries : QI := ⟨((1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481 : Rat) / (45045 * 2 ^ 507)), ((1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G022082F01AtanShifted : QI := ⟨((1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481 : Rat) / (45045 * 2 ^ 507)), ((1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G022082F01AtanPositive : QI := ⟨((535436165563482866626629201674362669121938054966803025270675150514096922466519918383616652423736284271041562499773895485238658505185652532810326097939808387616361565726221 : Rat) / (859165191650390625 * 2 ^ 507)), ((535436165563810811203085412092893865144198440085796622930047762919071791282776219922403648625141877899908910761587645816765017384227139723479213502176920754278497595087347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G022082F01AtanValue : QI := ⟨((817698229667 : Rat) / 549755813888), ((204424557417 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_42fef5ffdddba819 : q11EdgeS003G022082F01AtanSeries.lo = N3.frac (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00ac8cb79f18e68b : q11EdgeS003G022082F01AtanSeries.hi = N3.frac (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanSeries_exact : atser q11EdgeS003G022082F01AtanRatio = q11EdgeS003G022082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082F01AtanRatio q11EdgeS003G022082F01AtanDown q11EdgeS003G022082F01AtanUp q11EdgeS003G022082F01AtanH0 q11EdgeS003G022082F01AtanP6 q11EdgeS003G022082F01AtanSeries
    q11EdgeS003G022082F01AtanDown_exact q11EdgeS003G022082F01AtanUp_exact q11EdgeS003G022082F01AtanH0_exact q11EdgeS003G022082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F01AtanDown = N3.frac (45962829079) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G022082F01AtanUp = N3.frac (91925658159) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082F01AtanH0 = N3.frac (8717514962763946285306473221385352028817442516203713728357920026395107342972402456171570016118251486647563428880637814357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cdbc8f8e808541b1
  have hBridge7 : q11EdgeS003G022082F01AtanP6 = N3.frac (88895755974848680829033428918481988865697174410226348553880740118670469067554306100093054064292625395999761763964146790923673441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9d4e8ecea186fab8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (45962829079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45962829079 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G022082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (45962829079 : Int) * (8717514962763946285306473221385352028817442516203713728357920026395107342972402456171570016118251486647563428880637814357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (400681650227144312535078397806825462894781992866178982041560913509149487326898365907013661349924468133119608593451928153794923287203 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanH0) = N3.frac (400681650227144312535078397806825462894781992866178982041560913509149487326898365907013661349924468133119608593451928153794923287203) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45962829079 : Int) * (88895755974848680829033428918481988865697174410226348553880740118670469067554306100093054064292625395999761763964146790923673441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4085900437720462939833487514157483478374020313590486288284299280224468946476755075829024109952188218116511740281803620435291150903494790839 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanP6) = N3.frac (4085900437720462939833487514157483478374020313590486288284299280224468946476755075829024109952188218116511740281803620435291150903494790839) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4085900437720462939833487514157483478374020313590486288284299280224468946476755075829024109952188218116511740281803620435291150903494790839 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4085900437720462939833487514157483478374020313590486288284299280224468946476755075829024109952188218116511740281803620435291150903494790839 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanP6) / (13 : Rat)) = N3.frac (4085900437720462939833487514157483478374020313590486288284299280224468946476755075829024109952188218116511740281803620435291150903494790839) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((400681650227144312535078397806825462894781992866178982041560913509149487326898365907013661349924468133119608593451928153794923287203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4085900437720462939833487514157483478374020313590486288284299280224468946476755075829024109952188218116511740281803620435291150903494790839 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanH0) - ((q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanP6) / (13 : Rat))) = N3.frac (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((400681650227144312535078397806825462894781992866178982041560913509149487326898365907013661349924468133119608593451928153794923287203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4085900437720462939833487514157483478374020313590486288284299280224468946476755075829024109952188218116511740281803620435291150903494790839 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1574281775317540127345476716096885488808232180755060632221669537896462942947068102033668105920483898809102822242122169039115287292755439329532122934104320751 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanH0) + ((q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanP6) / (13 : Rat))) = N3.frac (1574281775317540127345476716096885488808232180755060632221669537896462942947068102033668105920483898809102822242122169039115287292755439329532122934104320751) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((91925658159 : Int) * 549755813888 - (45962829079 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G022082F01AtanUp - q11EdgeS003G022082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1574281775317540127345476716096885488808232180755060632221669537896462942947068102033668105920483898809102822242122169039115287292755439329532122934104320751 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanH0) + ((q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G022082F01AtanUp - q11EdgeS003G022082F01AtanDown)) = N3.frac (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G022082F01AtanSeries.lo = N3.frac (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42fef5ffdddba819
  have hBridge52 : q11EdgeS003G022082F01AtanSeries.hi = N3.frac (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00ac8cb79f18e68b
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanH0) - ((q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanP6) / (13 : Rat))) = q11EdgeS003G022082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanH0) + ((q11EdgeS003G022082F01AtanDown * q11EdgeS003G022082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G022082F01AtanUp - q11EdgeS003G022082F01AtanDown)) = q11EdgeS003G022082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2764f9f9af80267c : q11EdgeS003G022082F01AtanShifted.lo = N3.frac (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_349687b94aeb84cb : q11EdgeS003G022082F01AtanShifted.hi = N3.frac (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanShifted_exact : atanS q11EdgeS003G022082F01AtanReduced = q11EdgeS003G022082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082F01AtanReduced q11EdgeS003G022082F01AtanRatio q11EdgeS003G022082F01AtanIndex q11EdgeS003G022082F01AtanSeries q11EdgeS003G022082F01AtanShifted
    q11EdgeS003G022082F01AtanIndex_exact q11EdgeS003G022082F01AtanRatio_exact q11EdgeS003G022082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F01AtanSeries.lo = N3.frac (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42fef5ffdddba819
  have hBridge5 : q11EdgeS003G022082F01AtanSeries.hi = N3.frac (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00ac8cb79f18e68b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G022082F01AtanSeries.lo) = N3.frac (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G022082F01AtanSeries.hi) = N3.frac (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G022082F01AtanShifted.lo = N3.frac (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2764f9f9af80267c
  have hBridge17 : q11EdgeS003G022082F01AtanShifted.hi = N3.frac (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_349687b94aeb84cb
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G022082F01AtanSeries.lo) = q11EdgeS003G022082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G022082F01AtanSeries.hi) = q11EdgeS003G022082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G022082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fa5609dda65170b6 : q11EdgeS003G022082F01AtanPositive.lo = N3.frac (535436165563482866626629201674362669121938054966803025270675150514096922466519918383616652423736284271041562499773895485238658505185652532810326097939808387616361565726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb546d6d328c637d : q11EdgeS003G022082F01AtanPositive.hi = N3.frac (535436165563810811203085412092893865144198440085796622930047762919071791282776219922403648625141877899908910761587645816765017384227139723479213502176920754278497595087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F01AtanPositive_exact : atanP q11EdgeS003G022082F01AtanMagnitude = q11EdgeS003G022082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082F01AtanMagnitude q11EdgeS003G022082F01AtanReduced q11EdgeS003G022082F01AtanShifted q11EdgeS003G022082F01AtanPositive
    q11EdgeS003G022082F01AtanReduced_exact q11EdgeS003G022082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F01AtanMagnitude = N3.frac (19671240571434363873229) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (1 : Int) * 1644631753450000000000 < (19671240571434363873229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18026608817984363873228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082F01AtanShifted.lo = N3.frac (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2764f9f9af80267c
  have hBridge24 : q11EdgeS003G022082F01AtanShifted.hi = N3.frac (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_349687b94aeb84cb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1574281775334705552571182754922884518009408105589343542785188046867465228743738618388054866462270909113362465289106349228612816751779542608886803208960502511 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (535436165563482866626629201674362669121938054966803025270675150514096922466519918383616652423736284271041562499773895485238658505185652532810326097939808387616361565726221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082F01AtanShifted.hi) = N3.frac (535436165563482866626629201674362669121938054966803025270675150514096922466519918383616652423736284271041562499773895485238658505185652532810326097939808387616361565726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1574281775317511812055443313288712442739759069394555500260896355826485132753056146463869022007808403672020853577770621612755134393665822761856361715203806481 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (535436165563810811203085412092893865144198440085796622930047762919071791282776219922403648625141877899908910761587645816765017384227139723479213502176920754278497595087347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082F01AtanShifted.lo) = N3.frac (535436165563810811203085412092893865144198440085796622930047762919071791282776219922403648625141877899908910761587645816765017384227139723479213502176920754278497595087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082F01AtanPositive.lo = N3.frac (535436165563482866626629201674362669121938054966803025270675150514096922466519918383616652423736284271041562499773895485238658505185652532810326097939808387616361565726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa5609dda65170b6
  have hBridge46 : q11EdgeS003G022082F01AtanPositive.hi = N3.frac (535436165563810811203085412092893865144198440085796622930047762919071791282776219922403648625141877899908910761587645816765017384227139723479213502176920754278497595087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb546d6d328c637d
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (535436165563482866626629201674362669121938054966803025270675150514096922466519918383616652423736284271041562499773895485238658505185652532810326097939808387616361565726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (535436165563482866626629201674362669121938054966803025270675150514096922466519918383616652423736284271041562499773895485238658505185652532810326097939808387616361565726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082F01AtanShifted.hi) = q11EdgeS003G022082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (535436165563810811203085412092893865144198440085796622930047762919071791282776219922403648625141877899908910761587645816765017384227139723479213502176920754278497595087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (535436165563810811203085412092893865144198440085796622930047762919071791282776219922403648625141877899908910761587645816765017384227139723479213502176920754278497595087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082F01AtanShifted.lo) = q11EdgeS003G022082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082F01AtanValue_exact : atanI q11EdgeS003G022082F01AtanArgument = q11EdgeS003G022082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082F01AtanArgument q11EdgeS003G022082F01AtanMagnitude q11EdgeS003G022082F01AtanPositive q11EdgeS003G022082F01AtanValue
    q11EdgeS003G022082F01AtanMagnitude_exact q11EdgeS003G022082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F01AtanArgument = N3.frac (19671240571434363873229) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (0 : Int) * 1644631753450000000000 ≤ (19671240571434363873229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19671240571434363873229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082F01AtanPositive.lo = N3.frac (535436165563482866626629201674362669121938054966803025270675150514096922466519918383616652423736284271041562499773895485238658505185652532810326097939808387616361565726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa5609dda65170b6
  have hBridge10 : q11EdgeS003G022082F01AtanPositive.hi = N3.frac (535436165563810811203085412092893865144198440085796622930047762919071791282776219922403648625141877899908910761587645816765017384227139723479213502176920754278497595087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb546d6d328c637d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1635396459334 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (535436165563482866626629201674362669121938054966803025270675150514096922466519918383616652423736284271041562499773895485238658505185652532810326097939808387616361565726221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 263125917039499732748990281281925531328392377592592983450238831485879122738744747181801021635856870895166670254409326593470473296599917418283336260086865742201263275114496 rfl
  have hInt13 : (535436165563482866626629201674362669121938054966803025270675150514096922466519918383616652423736284271041562499773895485238658505185652532810326097939808387616361565726221 : Int) * 1099511627776 < ((1635396459334 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 96859141389898974611224879591119399852268366948446697805315025144712544397604289255496100700130318457523004273241902407042689108452347059468576643388334257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G022082F01AtanPositive.lo) = N3.frac (1635396459334) 1099511627776 := root129_rdn_cert (1635396459334 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1635396459336 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (535436165563810811203085412092893865144198440085796622930047762919071791282776219922403648625141877899908910761587645816765017384227139723479213502176920754278497595087347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 263719733689779828252380693880532973253029650430757950502133107389315810931579504693496889367382592065997844882564599338213582539749321012142161095116607210190240871350271 rfl
  have hInt17 : (535436165563810811203085412092893865144198440085796622930047762919071791282776219922403648625141877899908910761587645816765017384227139723479213502176920754278497595087347 : Int) * 1099511627776 ≤ (1635396459336 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 96265324739618879107834466992511957927631094110281730753420749241275856204769531743800232968604597286691829645086629662299579865302943465609751808358592789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G022082F01AtanPositive.hi) = N3.frac (1635396459336) 1099511627776 := root129_rup_cert (1635396459336 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082F01AtanValue.lo = N3.frac (817698229667) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G022082F01AtanValue.hi = N3.frac (204424557417) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1635396459334 : Int) * 549755813888 = (817698229667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082F01AtanPositive.lo) = q11EdgeS003G022082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1635396459336 : Int) * 137438953472 = (204424557417 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082F01AtanPositive.hi) = q11EdgeS003G022082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082F01 : EV := ⟨⟨((2022247477583 : Rat) / 1099511627776), ((2022247477589 : Rat) / 1099511627776)⟩, ⟨((2974797439937 : Rat) / 2199023255552), ((2974797439939 : Rat) / 2199023255552)⟩, ⟨((817698229667 : Rat) / 549755813888), ((204424557417 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G022082F01AtU_exact : edge q11EdgeS003G022082F01U q11EdgeS003G022082Y = q11EdgeS003G022082F01 := by
  refine q11Edge082_exact q11EdgeS003G022082F01U q11EdgeS003G022082Y q11EdgeS003G022082F01LogArgument q11EdgeS003G022082F01AtanArgument q11EdgeS003G022082F01LogValue q11EdgeS003G022082F01AtanValue q11EdgeS003G022082F01
    q11EdgeS003G022082F01LogArgument_exact q11EdgeS003G022082F01AtanArgument_exact q11EdgeS003G022082F01LogValue_exact q11EdgeS003G022082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F01U = N3.frac (19671240571434363873229) (5103156446461967605000) := rfl
  have hBridge5 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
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
  have hInt17 : 0 < (5103156446461967605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5103156446461967604999 rfl
  have hInt18 : (0 : Int) * 5103156446461967605000 ≤ (19671240571434363873229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19671240571434363873229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082F01LogValue.lo = N3.frac (2974797439937) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G022082F01LogValue.hi = N3.frac (2974797439939) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2974797439937 : Int) * (2199023255552 : Int) = (2974797439937 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.lo) = N3.frac (2974797439937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2974797439939 : Int) * (2199023255552 : Int) = (2974797439939 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.hi) = N3.frac (2974797439939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082F01AtanValue.lo = N3.frac (817698229667) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G022082F01AtanValue.hi = N3.frac (204424557417) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2974797439937 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (775774184385 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.lo) - (1 : Rat)) = N3.frac (775774184385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2244391940497994318979732078592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19671240571434363873229 : Int) * (775774184385 : Int) * (2244391940497994318979732078592000 : Int) = (3052088122029122992663107402265833 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.lo) - (1 : Rat))) = N3.frac (3052088122029122992663107402265833) (2244391940497994318979732078592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (817698229667 : Int) * (4383578008785145154257289216 : Int) = (2101269489453435968126796875 : Int) * 1020631289292393521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082F01AtanValue.lo) = N3.frac (2101269489453435968126796875) (4383578008785145154257289216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2244391940497994318979732078592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2244391940497994318979732078592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3052088122029122992663107402265833 : Int) * 4383578008785145154257289216 + (2101269489453435968126796875 : Int) * 2244391940497994318979732078592000) * (2244391940497994318979732078592000 : Int) = (4127938100629282208344027402265833 : Int) * 2244391940497994318979732078592000 * 4383578008785145154257289216 := rfl
  have hBridge57 : ((q11EdgeS003G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F01AtanValue.lo)) = N3.frac (4127938100629282208344027402265833) (2244391940497994318979732078592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2974797439939 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (775774184387 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.hi) - (1 : Rat)) = N3.frac (775774184387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19671240571434363873229 : Int) * (775774184387 : Int) * (11221959702489971594898660392960000 : Int) = (15260440610184957444458405739075623 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.hi) - (1 : Rat))) = N3.frac (15260440610184957444458405739075623) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1095894502196286288564322304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (204424557417 : Int) * (1095894502196286288564322304 : Int) = (525317372364001426310390625 : Int) * 1020631289292393521 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082F01AtanValue.hi) = N3.frac (525317372364001426310390625) (1095894502196286288564322304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1095894502196286288564322304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15260440610184957444458405739075623 : Int) * 1095894502196286288564322304 + (525317372364001426310390625 : Int) * 11221959702489971594898660392960000) * (11221959702489971594898660392960000 : Int) = (20639690503192332049876805739075623 : Int) * 11221959702489971594898660392960000 * 1095894502196286288564322304 := rfl
  have hBridge77 : ((q11EdgeS003G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F01AtanValue.hi)) = N3.frac (20639690503192332049876805739075623) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2244391940497994318979732078592000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2022247477583 : Int) * 2244391940497994318979732078592000 ≤ (4127938100629282208344027402265833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1788134399390440439033278295441408 rfl
  have hInt80 : (4127938100629282208344027402265833 : Int) * 1099511627776 < ((2022247477583 : Int)+1) * 2244391940497994318979732078592000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456257541107553879946453783150591 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F01AtanValue.lo))) = N3.frac (2022247477583) 1099511627776 := root129_rdn_cert (2022247477583 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11221959702489971594898660392960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2022247477589 : Int)-1) * 11221959702489971594898660392960000 < (20639690503192332049876805739075623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3321555911956150294776101310824447 rfl
  have hInt84 : (20639690503192332049876805739075623 : Int) * 1099511627776 ≤ (2022247477589 : Int) * 11221959702489971594898660392960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7900403790533821300122559082135552 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F01AtanValue.hi))) = N3.frac (2022247477589) 1099511627776 := root129_rup_cert (2022247477589 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082F01.g.lo = N3.frac (2022247477583) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2022247477583 : Int) * 1099511627776 = (2022247477583 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F01AtanValue.lo))) = q11EdgeS003G022082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082F01.g.hi = N3.frac (2022247477589) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2022247477589 : Int) * 1099511627776 = (2022247477589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F01AtanValue.hi))) = q11EdgeS003G022082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082F01.l.lo = N3.frac (2974797439937) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2974797439937 : Int) * 2199023255552 = (2974797439937 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.lo) = q11EdgeS003G022082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082F01.l.hi = N3.frac (2974797439939) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2974797439939 : Int) * 2199023255552 = (2974797439939 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F01LogValue.hi) = q11EdgeS003G022082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082F01.a.lo = N3.frac (817698229667) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (817698229667 : Int) * 549755813888 = (817698229667 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G022082F01AtanValue.lo = q11EdgeS003G022082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082F01.a.hi = N3.frac (204424557417) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (204424557417 : Int) * 137438953472 = (204424557417 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G022082F01AtanValue.hi = q11EdgeS003G022082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082F01_exact : edge (q11EdgeS003G022082X + frequencyEdge 1) q11EdgeS003G022082Y = q11EdgeS003G022082F01 := by
  rw [q11EdgeS003G022082F01U_exact]
  exact q11EdgeS003G022082F01AtU_exact

end Li2Lean.P0.Q11Data
end
